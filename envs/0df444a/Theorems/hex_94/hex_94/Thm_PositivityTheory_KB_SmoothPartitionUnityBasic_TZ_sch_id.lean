-- Prove2me | Theorems.hex_94.hex_94.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_id
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:20:22.680255+00:00
-- url     : https://prove2.me/theorems/94949dc2-b03d-4c92-9dde-c80a5cd83e23
-- title:
--   TZ: sch id
-- statement:
--   The TZ construction uses the sch id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L132-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L132-L160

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_id (hs : G.IsHermitian) (ha : G 0 0 ≠ 0) (y0 : ℝ) (y : Fin d → ℝ) :
    (Fin.cons y0 y : Fin (d + 1) → ℝ) ⬝ᵥ (G *ᵥ Fin.cons y0 y) =
      G 0 0 * (y0 + (∑ j, G 0 j.succ * y j) / G 0 0) ^ 2 + y ⬝ᵥ (sch G *ᵥ y) := by sorry
