-- Prove2me | Theorems.hex_a8.hex_f1.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TraceLipschitz_alg_bound
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.alg_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:15.238837+00:00
-- url     : https://prove2.me/theorems/a8f1b066-0c3e-4594-84e3-393004bd2d11
-- title:
--   Trace Lipschitz: alg bound
-- statement:
--   The Trace Lipschitz construction uses the alg bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L90-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L90-L123

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.alg_bound {s A δ Zh FinalFormK Sh Sk M m C₁ c : ℝ} (hs : 0 < s) (hm : 0 < m) (hZh : m ≤ Zh)
    (hZk : m ≤ FinalFormK) (hM : M ≤ C₁ * m) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hSh0 : 0 ≤ Sh) (hSh : Sh ≤ 4 * s * A * Zh) (hS : |Sk - Sh| ≤ M * δ * s * A * c)
    (hZ : |FinalFormK - Zh| ≤ M * δ * c) :
    |(s ^ 2 * FinalFormK)⁻¹ * Sk - (s ^ 2 * Zh)⁻¹ * Sh| ≤ C₁ * (5 * c) * δ / s * A := by sorry
