-- Prove2me | Theorems.hex_7f.hex_dc.Thm_GlobalTheory_InterpLimit_iteratedFDeriv_frac_mul_le
-- name    : GlobalTheory.InterpLimit.iteratedFDeriv_frac_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:23.393423+00:00
-- url     : https://prove2.me/theorems/7fdc97d6-5c30-5a3a-8694-06e7bfe88ee8
-- title:
--   Interp Limit: iterated FDeriv frac mul le
-- statement:
--   The Interp Limit construction uses the iterated FDeriv frac mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L12-L48

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit

theorem GlobalTheory.InterpLimit.iteratedFDeriv_frac_mul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W K : Set E} {w : E → ℝ} {g : E → ℂ}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ x ∈ W, 0 ≤ w x) (hg : ContDiffOn ℝ ∞ g W) (k : ℕ) :
    ∃ M : ℝ, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => ((ε * w y / (1 + ε * w y) : ℝ) : ℂ) * g y) x‖ ≤ ε * M := by sorry
