-- Prove2me | Theorems.hex_a9.hex_96.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_GeometricWindowBounds_geom_quarter
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geom_quarter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:41:58.994969+00:00
-- url     : https://prove2.me/theorems/a996512e-e0e0-435d-a46e-ed48324a6514
-- title:
--   Geometric Window Bounds: geom quarter
-- statement:
--   The Geometric Window Bounds construction uses the geom quarter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L7-L10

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geom_quarter (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by sorry
