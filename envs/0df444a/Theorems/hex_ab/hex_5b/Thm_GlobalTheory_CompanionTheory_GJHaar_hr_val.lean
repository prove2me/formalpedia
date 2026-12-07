-- Prove2me | Theorems.hex_ab.hex_5b.Thm_GlobalTheory_CompanionTheory_GJHaar_hr_val
-- name    : GlobalTheory.CompanionTheory.GJHaar.hr_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:43.376569+00:00
-- url     : https://prove2.me/theorems/ab5b28e1-1afa-5c75-b6ec-a2e90f3fa860
-- title:
--   GJHaar: hr val
-- statement:
--   The GJHaar construction uses the hr val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L113-L119

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJHaar.hr_val {r : Fin 2 → F} (h : r 1 ≠ 0) :
    ((hr r : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![(r 1)⁻¹, 0; r 0, r 1] := by sorry
