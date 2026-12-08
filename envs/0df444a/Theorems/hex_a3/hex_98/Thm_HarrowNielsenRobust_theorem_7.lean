-- Prove2me | Theorems.hex_a3.hex_98.Thm_HarrowNielsenRobust_theorem_7
-- name    : HarrowNielsenRobust.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:11.881478+00:00
-- url     : https://prove2.me/theorems/a3982a52-410c-524b-87a3-af22db7065c2
-- title:
--   Theorem 7 (corrected: the "only if" fails at $p=0$) — when $\mathcal E=p\mathcal F+(1-p)\mathcal G$ for a gate $\mathcal G$
-- statement:
--   Let $\mathcal E,\mathcal F$ be trace-preserving quantum operations on $A\otimes B$ and $0\le p\le1$. There is a trace-preserving quantum operation $\mathcal G$ with $\mathcal E=p\mathcal F+(1-p)\mathcal G$ if and only if $p=0$, or the support of $\rho(\mathcal F)$ is contained in the support of $\rho(\mathcal E)$ and $p\le1/\lambda_1(\rho(\mathcal E)^{-1}\rho(\mathcal F))$ (Eq. (84); $\lambda_1$ the largest eigenvalue, the inverse a generalized inverse).
--
--   Differences from the source:
--   - correction: for 0 ≤ p ≤ 1: ∃ G ↔ supp ρ(F) ⊆ supp ρ(E) ∧ p ≤ 1/λ_1 → for 0 ≤ p ≤ 1: ∃ G ↔ (p = 0 ∨ (supp ρ(F) ⊆ supp ρ(E) ∧ p λ_1 ≤ 1)); reason: at p = 0 the left side always holds (G = E) but the support condition can fail (E, F two different unitary gates on a qubit: ρ(E), ρ(F) distinct pure states), so the "only if" is false at p = 0; the proof (via Theorem 8) uses p > 0 when dividing by p
--   - encoding: p ≤ 1/λ_1(ρ(E)^{-1}ρ(F)), generalized inverse → p * lamRel (choi E) (choi F) ≤ 1 with lamRel ρ σ = λ_max(ρ^{-1/2} σ ρ^{-1/2}) (generalized inverse square root); reason: ρ^{-1}σ = ρ^{-1/2}(ρ^{-1/2}σ) and ρ^{-1/2}σρ^{-1/2} have the same nonzero eigenvalues; λ_1 > 0 under the support condition, so p ≤ 1/λ_1 ⟺ p λ_1 ≤ 1
--   - encoding: ρ(E) on R_A A B R_B, cut R_A A : B R_B (Eq. (5)) → choi E indexed by ((r,x),(y,s)) ∈ (a×a)×(b×b); the cut is the outer product; reason: same operator, reordered tensor factors
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
-- source:
--   arXiv:quant-ph/0301108v1, Theorem 7, p. 13

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Theorem 7, arXiv:quant-ph/0301108v1, p. 13 (corrected at `p = 0`). Let `E`, `F` be
trace-preserving quantum operations on `A ⊗ B` and `0 ≤ p ≤ 1`. There is a trace-preserving
quantum operation `G` with `E = pF + (1 − p)G` if and only if `p = 0`, or the support of `ρ(F)` is
contained in the support of `ρ(E)` and `p ≤ 1/λ_1(ρ(E)^{-1} ρ(F))` (generalized inverse; written
`p · λ_1 ≤ 1`). -/
theorem theorem_7 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (E F : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) (hF : IsChannel F)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ G : MatrixMap (a × b) (a × b) ℂ, IsChannel G ∧
        E = ((p : ℝ) : ℂ) • F + ((1 - p : ℝ) : ℂ) • G) ↔
      (p = 0 ∨ (support (choi F) ≤ support (choi E) ∧ p * lamRel (choi E) (choi F) ≤ 1)) := by sorry

end HarrowNielsenRobust
