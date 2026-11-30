-- Prove2me | Theorems.hex_b8.hex_8b.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_reidx
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.reidx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:08.965615+00:00
-- url     : https://prove2.me/theorems/b88bdf38-dcd2-4843-982f-860a1bd8487e
-- title:
--   TZ: reidx
-- statement:
--   The TZ construction uses the reidx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L265-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L265-L287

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.reidx {d : ℕ} {C : ℝ} (core : ∀ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → Cov G (C / δ))
    (ι : Type) [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = d) (G : Matrix ι ι ℝ)
    (hG : G.PosDef) (δ : ℝ) (hδ : 0 < δ) (hD : Dual G δ) : Cov G (C / δ) := by sorry
