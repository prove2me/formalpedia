-- Prove2me | Theorems.hex_55.hex_c7.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_conj_skew
-- name    : GlobalTheory.CompanionTheory.RealCount.DerivRep.conj_skew
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:18.991135+00:00
-- url     : https://prove2.me/theorems/55c7247b-e732-56ba-80b7-11968ff34a13
-- title:
--   Deriv Rep: conj skew
-- statement:
--   The Deriv Rep construction uses the conj skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L53-L56

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.DerivRep.conj_skew (k : (Un n)) {X : (Mn n)} (hX : Xᴴ = -X) :
    ((k : (Mn n)) * X * star (k : (Mn n)))ᴴ = -((k : (Mn n)) * X * star (k : (Mn n))) := by sorry
