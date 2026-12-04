-- Prove2me | Theorems.hex_50.hex_41.Thm_GlobalTheory_CompanionTheory_SiegelEscape_detModule_aR
-- name    : GlobalTheory.CompanionTheory.SiegelEscape.detModule_aR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:57.301394+00:00
-- url     : https://prove2.me/theorems/50418136-3631-51c0-ad1f-d44f1347d8c2
-- title:
--   Siegel Escape: det Module a R
-- statement:
--   The Siegel Escape construction uses the det Module a R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L47-L58

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f0.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleVecMulUnipMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
  GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Rs.An
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelEscape
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelEscape.detModule_aR {r : ℕ} (hr : r ≤ n) (t : ℝ) :
    (detModule K n (aR K n r t) : ℝ) = Real.exp (r * t) ^ Module.finrank ℚ K := by sorry
