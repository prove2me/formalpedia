-- Prove2me | Theorems.hex_75.hex_2e.Thm_RamanujanLiftTower136_Tower_lift_spectrum_union
-- name    : RamanujanLiftTower136.Tower.lift_spectrum_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:00:28.011846+00:00
-- url     : https://prove2.me/theorems/752e23b8-4bc4-5c91-a885-bd41cc32b565
-- title:
--   (6.5): $\mathrm{spec}(\hat A)=\mathrm{spec}(A)\cup\mathrm{spec}(B)$ for a $2$-lift with signed operator $B$
-- statement:
--   This is the eigenvalue form of the decomposition $A_{n+1,p}\simeq A_{n,p}\oplus B_{n,p}$ in (6.5): the eigenvalues of a $2$-lift are exactly the eigenvalues of the base graph together with those of the signed adjacency operator.
--
--   **Setting.** Let $V$ be a vertex set, $f_1,\dots,f_d:V\to V$ neighbor maps, and $\beta(t,j)\in\{0,1\}$ lift bits. The lifted adjacency on $V\times\{0,1\}$, the base adjacency, and the signed adjacency are
--   $$(\hat AH)(t,b)=\sum_jH\big(f_j(t),b\oplus\beta(t,j)\big),\qquad (Ah)(t)=\sum_jh(f_j(t)),\qquad (Bh)(t)=\sum_j(-1)^{\beta(t,j)}h(f_j(t)).$$
--
--   **Statement.** For every real $\lambda$, $\lambda$ is an eigenvalue of $\hat A$ (with a nonzero real eigenfunction) if and only if it is an eigenvalue of $A$ or an eigenvalue of $B$:
--   $$\operatorname{spec}\hat A=\operatorname{spec}A\ \cup\ \operatorname{spec}B .$$
--
--   The proof follows the source's splitting of lifted functions into fiber-symmetric and fiber-antisymmetric parts: on the first subspace the lifted action is $A_{n,p}$, and on the second it is $B_{n,p}$. Combined with Proposition 5.1 at level $n+1$, every eigenvalue of $B_{n,p}$ is bounded by $2\sqrt p$.
--
--   **Formalization Note** No finiteness is needed; eigenfunctions are arbitrary nonzero real functions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, Proposition 6.2, equation (6.5) A_{n+1,p} ≃ A_{n,p} ⊕ B_{n,p} and its proof: 'The functions on the lifted vertices split into functions constant on each fiber and functions that change sign between its two points. In the first subspace the adjacency action is A_{n,p}. In the second it is B_{n,p}. This proves the direct sum.'

import Mathlib

theorem RamanujanLiftTower136.Tower.lift_spectrum_union :
    ∀ {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool) (lam : ℝ),
      (∃ H : V × Bool → ℝ, H ≠ 0 ∧ ∀ x, ∑ j, H (f j x.1, xor x.2 (β x.1 j)) = lam * H x) ↔
      ((∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, h (f j t) = lam * h t) ∨
       (∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, (if β t j then (-1 : ℝ) else 1) * h (f j t) = lam * h t)) := by sorry
