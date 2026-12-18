-- Prove2me | Theorems.hex_96.hex_61.Thm_GeneralQPA_theorem_S5_13
-- name    : GeneralQPA.theorem_S5_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:42.02978+00:00
-- url     : https://prove2.me/theorems/9661ea32-aa96-554f-82c8-fa83a89bd6c3
-- title:
--   Theorem S5.13 — raising constraints raises Weyl averages of monotone functions
-- statement:
--   Let $[\lambda]_g$ be a generalized Young diagram, $p\in\mathbb R^d_{\ge0}$, and $x,x'$ constraints with $x_l\le x'_l$, $x_u\le x'_u$ entrywise and $s^{[\lambda]_g|x}(p),s^{[\lambda]_g|x'}(p)>0$. If $F$ is nondecreasing in every entry of the filling, then
--
--   $$\langle F\rangle_{W(p,[\lambda]_g|x)}\le\langle F\rangle_{W(p,[\lambda]_g|x')},\qquad \langle F\rangle_{W(p,[\lambda]_g|x)}=\frac{\sum_{\{w\}_g\vdash_d[\lambda]_g|x}F(\{w\}_g)\,p^{\#(\{w\}_g)}}{s^{[\lambda]_g|x}(p)}.$$
--
--   This is the main monotonicity tool for generalized Young diagrams with constraints.
--
--   Differences from the source:
--   - encoding: symbols 1, …, d and constraint bounds in {1, …, d} → symbols Fin d (0-based) and ℤ-valued bounds restricted to {0, …, d − 1}; reason: a relabelling
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.13, p. 44 (PDF 60)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.13 (Monotonicity of Weyl averages with constraints), PDF 60. For constraints
`x ≤ x′` of a gYD with `s^{[λ]_g|x}(p), s^{[λ]_g|x′}(p) > 0` (`p ≥ 0`) and `F` nondecreasing in
every entry, `⟨F⟩_{W(p,[λ]_g|x)} ≤ ⟨F⟩_{W(p,[λ]_g|x′)}` (Eq. (S301)). -/
theorem theorem_S5_13 {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ) (hx : IsConstraint d x) (hx' : IsConstraint d x')
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) :
    weylAvgG Λ x F p ≤ weylAvgG Λ x' F p := by sorry

end GeneralQPA
