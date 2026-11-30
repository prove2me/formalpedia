-- Prove2me | Theorems.hex_7b.hex_ea.Thm_GlobalTheory_CompanionTheory_RealCount_dualAct_apply
-- name    : GlobalTheory.CompanionTheory.RealCount.dualAct_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:03:50.789647+00:00
-- url     : https://prove2.me/theorems/7beaabfb-01a2-5df8-be57-9d86ec7e99a5
-- title:
--   Real Count: dual Act apply
-- statement:
--   The Real Count construction uses the dual Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryEuclideanModel.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryEuclideanModel.lean#L60-L62

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.dualAct_apply (E : KMod n) (T : E.V →L[ℂ] E.V) (v) :
    dualAct E T v = dualCoord E ((dualCoord E).symm v ∘L T) := by sorry
