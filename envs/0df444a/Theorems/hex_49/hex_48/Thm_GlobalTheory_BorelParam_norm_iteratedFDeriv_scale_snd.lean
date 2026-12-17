-- Prove2me | Theorems.hex_49.hex_48.Thm_GlobalTheory_BorelParam_norm_iteratedFDeriv_scale_snd
-- name    : GlobalTheory.BorelParam.norm_iteratedFDeriv_scale_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:06:35.650478+00:00
-- url     : https://prove2.me/theorems/4948186e-dab7-58c6-b2ab-d70f0ff036d2
-- title:
--   Borel Param: norm iterated FDeriv scale snd
-- statement:
--   The Borel Param construction uses the norm iterated FDeriv scale snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L41-L61

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem GlobalTheory.BorelParam.norm_iteratedFDeriv_scale_snd (g : E × F → G) (hg : ContDiff ℝ ∞ g) (k : ℕ) (M l : ℝ)
    (hl : 1 ≤ l) (hM : ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M) (x : E × F) :
    ‖iteratedFDeriv ℝ k (fun y : E × F => g (y.1, l • y.2)) x‖ ≤ M * l ^ k := by sorry
