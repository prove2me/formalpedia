-- Prove2me | Theorems.hex_8b.hex_b3.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_meas
-- name    : PositivityTheory.KB.SpectralGap.UnfoldA.avg_meas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:59:19.055135+00:00
-- url     : https://prove2.me/theorems/8bb370b2-db93-5609-85eb-ba3b715224f9
-- title:
--   Unfold A: avg meas
-- statement:
--   The Unfold A construction uses the avg meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PUnfoldA.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PUnfoldA.lean#L80-L89

import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PUnfoldA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.UnfoldA
open PositivityTheory.KB.SpectralGap
variable {Λ S : Type} [Group Λ] [Group S]

theorem PositivityTheory.KB.SpectralGap.UnfoldA.avg_meas [MeasurableSpace S] [MeasurableMul S] (j : Λ →* S) (B K : Subgroup Λ)
    (hi : (B.subgroupOf K).index ≠ 0) (u : S → ℝ) (hu : Measurable u) :
    Measurable (avg j B K u) := by sorry
