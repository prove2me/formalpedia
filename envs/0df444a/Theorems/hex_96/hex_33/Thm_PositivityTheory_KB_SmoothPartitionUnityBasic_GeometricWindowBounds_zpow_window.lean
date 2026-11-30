-- Prove2me | Theorems.hex_96.hex_33.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_GeometricWindowBounds_zpow_window
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.zpow_window
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:11.132345+00:00
-- url     : https://prove2.me/theorems/9633b4b9-7dbd-57c2-87dc-568c23f55cc4
-- title:
--   Geometric Window Bounds: zpow window
-- statement:
--   The Geometric Window Bounds construction uses the zpow window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L54-L61

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.zpow_window {x0 y0 : ℝ} (hx : 0 < x0) (hy : 0 < y0) :
    ∃ a b : ℤ, ∀ n : ℤ, x0 < (4 : ℝ) ^ n → (4 : ℝ) ^ n < y0 → n ∈ Finset.Icc a b := by sorry
