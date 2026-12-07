-- Prove2me | Theorems.hex_9e.hex_eb.Thm_GlobalTheory_CompanionTheory_GJHaar_g_val
-- name    : GlobalTheory.CompanionTheory.GJHaar.g_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:01.785742+00:00
-- url     : https://prove2.me/theorems/9eebff90-c5f6-5cf2-8051-34dc46c7534d
-- title:
--   GJHaar: g val
-- statement:
--   The GJHaar construction uses the g val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L121-L128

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

theorem GlobalTheory.CompanionTheory.GJHaar.g_val (x : F) (y : Fˣ) {r : Fin 2 → F} (h : r 1 ≠ 0) :
    ((uni2 x * dg2 y 1 * hr r : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![(y : F) / r 1 + x * r 0, x * r 1; r 0, r 1] := by sorry
