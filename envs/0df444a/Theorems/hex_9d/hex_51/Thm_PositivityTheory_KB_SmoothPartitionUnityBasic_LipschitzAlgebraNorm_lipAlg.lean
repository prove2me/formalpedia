-- Prove2me | Theorems.hex_9d.hex_51.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_LipschitzAlgebraNorm_lipAlg
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.lipAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:11.044056+00:00
-- url     : https://prove2.me/theorems/9d51aa10-aa10-53dd-b677-e4de0ee6a9c8
-- title:
--   Lipschitz Algebra Norm: lip Alg
-- statement:
--   The Lipschitz Algebra Norm construction uses the lip Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L86-L104

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.lipAlg (δ Ah Ak H K : ℝ) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hAh : 0 < Ah) (h1 : (1 - δ) * Ah ≤ Ak)
    (h2 : Ak ≤ (1 + δ) * Ah) (hH : 0 ≤ H) (hK : |K - H| ≤ δ * H) :
    |Ak⁻¹ * K - Ah⁻¹ * H| ≤ 3 * δ * (Ah⁻¹ * H) := by sorry
