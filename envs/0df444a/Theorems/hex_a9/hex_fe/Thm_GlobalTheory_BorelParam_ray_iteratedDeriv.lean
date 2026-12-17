-- Prove2me | Theorems.hex_a9.hex_fe.Thm_GlobalTheory_BorelParam_ray_iteratedDeriv
-- name    : GlobalTheory.BorelParam.ray_iteratedDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:06:36.510362+00:00
-- url     : https://prove2.me/theorems/a9fee025-5dad-584d-bc8f-31071edd2329
-- title:
--   Borel Param: ray iterated Deriv
-- statement:
--   The Borel Param construction uses the ray iterated Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L13-L21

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

theorem GlobalTheory.BorelParam.ray_iteratedDeriv (f : E → G) (hf : ContDiff ℝ ∞ f) (a v : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (a + t • v)) 0 = iteratedFDeriv ℝ n f a (fun _ => v) := by sorry
