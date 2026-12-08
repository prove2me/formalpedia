-- Prove2me | Theorems.hex_c1.hex_72.Thm_LatticeTrotter_lemma_1
-- name    : LatticeTrotter.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:18.254122+00:00
-- url     : https://prove2.me/theorems/c1726cfe-0727-5810-b89e-3cd739479acc
-- title:
--   Lemma 1: $F(t)=O(t^{p+1})$ iff $F(0)=F'(0)=\dots=F^{(p)}(0)=0$
-- statement:
--   Let $F:\mathbb R\to$ `Matrix ι ι ℂ` be an infinitely differentiable operator-valued function and let $p\ge1$ be an integer. Then $F(t)=O(t^{p+1})$ as $t\to0$ if and only if $F(0)=F'(0)=\dots=F^{(p)}(0)=0$.
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
--   - encoding: F(t) = O(t^{p+1}) (as t → 0) → F =O[𝓝 0] (t ↦ |t|^{p+1}) (Asymptotics.IsBigO); reason: the order conditions are local at t = 0; |t|^{p+1} and t^{p+1} have the same norm
-- source:
--   arXiv:1901.00564v2, Lemma 1, Supplementary Material p. S2 (PDF 9)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Lemma 1 (arXiv:1901.00564v2, Supplementary Material p. S2, PDF 9). An infinitely
differentiable operator-valued `F` satisfies `F(t) = O(t^{p+1})` as `t → 0` iff
`F(0) = F'(0) = ⋯ = F^{(p)}(0) = 0`. -/
theorem lemma_1 {ι : Type} [Fintype ι] [DecidableEq ι] (F : ℝ → Matrix ι ι ℂ)
    (hF : ContDiff ℝ ∞ F) (p : ℕ) (hp : 1 ≤ p) :
    (F =O[nhds 0] fun t : ℝ => |t| ^ (p + 1)) ↔ ∀ j : ℕ, j ≤ p → iteratedDeriv j F 0 = 0 := by sorry

end LatticeTrotter
