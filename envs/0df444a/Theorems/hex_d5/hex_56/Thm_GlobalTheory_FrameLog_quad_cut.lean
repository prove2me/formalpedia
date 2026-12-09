-- Prove2me | Theorems.hex_d5.hex_56.Thm_GlobalTheory_FrameLog_quad_cut
-- name    : GlobalTheory.FrameLog.quad_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:40:14.005462+00:00
-- url     : https://prove2.me/theorems/d556da37-ea43-553d-83c9-677b00b586e8
-- title:
--   Frame Log: quad cut
-- statement:
--   The Frame Log construction uses the quad cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L370-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L370-L384

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}

theorem GlobalTheory.FrameLog.quad_cut {τ : X.Ψ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : FD.gram τ.1 X.Gm P = diagonal fun a : Fin N => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) (W : Matrix (Fin N) (Fin N) ℂ)
    (t : ℝ) {v : Fin N → ℂ} (hv : ∀ a : Fin N, ¬ (a : ℕ) < X.p0 → v a = 0) :
    (hermC τ.1 X.Gm ((P * (1 + (1 - pr N X.p0) * (t • W) * pr N X.p0)) *ᵥ v)
      ((P * (1 + (1 - pr N X.p0) * (t • W) * pr N X.p0)) *ᵥ v)).re =
      ∑ i, Complex.normSq (v i) - t ^ 2 * ∑ i, Complex.normSq ((((1 - pr N X.p0) * W * pr N X.p0) *ᵥ v) i) := by sorry
