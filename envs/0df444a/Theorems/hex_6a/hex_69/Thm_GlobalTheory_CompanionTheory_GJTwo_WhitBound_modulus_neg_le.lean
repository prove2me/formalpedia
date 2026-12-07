-- Prove2me | Theorems.hex_6a.hex_69.Thm_GlobalTheory_CompanionTheory_GJTwo_WhitBound_modulus_neg_le
-- name    : GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_neg_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:52.800415+00:00
-- url     : https://prove2.me/theorems/6a695ded-5a48-5667-9b38-c96a6de193f6
-- title:
--   Whit Bound: modulus neg le
-- statement:
--   The Whit Bound construction uses the modulus neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerBoundOnBoundedRows.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerBoundOnBoundedRows.lean#L35-L39

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhitBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_neg_le (x : F) : modulus (-x) ≤ modulus x := by sorry
