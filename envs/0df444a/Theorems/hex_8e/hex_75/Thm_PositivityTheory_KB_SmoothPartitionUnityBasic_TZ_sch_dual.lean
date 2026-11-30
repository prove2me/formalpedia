-- Prove2me | Theorems.hex_8e.hex_75.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_dual
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:19.749019+00:00
-- url     : https://prove2.me/theorems/8e75a5a0-1ad8-4b96-b8bf-ef0c73606082
-- title:
--   TZ: sch dual
-- statement:
--   The TZ construction uses the sch dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L183-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L183-L226

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_dual (hG : G.PosDef) (δ : ℝ) (hD : Dual G δ) : Dual (sch G) δ := by sorry
