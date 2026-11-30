-- Prove2me | Theorems.hex_94.hex_1b.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_quad_reindex
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:58.574242+00:00
-- url     : https://prove2.me/theorems/941b6a6f-2673-4936-a948-0824affccd29
-- title:
--   TZ: quad reindex
-- statement:
--   The TZ construction uses the quad reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L257-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L257-L263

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (G : Matrix ι ι ℝ)
    (y : κ → ℝ) : y ⬝ᵥ (G.submatrix e.symm e.symm *ᵥ y) = (y ∘ e) ⬝ᵥ (G *ᵥ (y ∘ e)) := by sorry
