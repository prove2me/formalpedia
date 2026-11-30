-- Prove2me | Theorems.hex_ca.hex_e9.Thm_RamanujanLiftTower136_Tower_connected_nonbipartite
-- name    : RamanujanLiftTower136.Tower.connected_nonbipartite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:58:28.344016+00:00
-- url     : https://prove2.me/theorems/cae9be33-6eaa-5494-ad79-488801cf2400
-- title:
--   After Prop 5.1: bound $\sigma<d$ off constants $\Rightarrow$ eigenvalue $d$ simple and $-d$ absent
-- statement:
--   This is the deduction following Proposition 5.1: a Ramanujan-type bound on the complement of the constants forces connectedness and non-bipartiteness.
--
--   **Setting.** Let $V$ be a finite vertex set and let $f_1,\dots,f_d$ be permutations of $V$ closed under inversion through an involution $r$ of $\{1,\dots,d\}$, i.e. $f_{r(j)}=f_j^{-1}$. The adjacency operator is
--   $$(Ah)(t)=\sum_{j=1}^d h(f_j(t)),$$
--   which is self-adjoint for the counting inner product.
--
--   **Statement.** Suppose $0\le\sigma<d$ and every real function $w$ with $\sum_t w(t)=0$ satisfies
--   $$|\langle w,Aw\rangle|\le\sigma\,\|w\|^2 .$$
--   Then:
--
--   1. **Connectedness.** Every eigenvector of $A$ with eigenvalue $d$ is constant; that is, the eigenvalue $d$ has multiplicity one.
--
--   2. **Non-bipartiteness.** $-d$ is not an eigenvalue of $A$: the only $h$ with $Ah=-dh$ is $h=0$.
--
--   With $d=p+1$ and $\sigma=2\sqrt p<p+1$, this is the paper's remark after Proposition 5.1. An additional eigenvector of eigenvalue $d$ could be chosen orthogonal to the constants, contradicting the bound; this proves connectedness, and the absence of $-d$ proves non-bipartiteness.
--
--   **Formalization Note** Neighbor maps are given as permutations closed under inversion, matching the rotation-map description of the graphs $\Gamma_{n,p}$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, paragraph after the proof of Proposition 5.1: 'Since p + 1 > 2√p, the eigenvalue d = p + 1 has multiplicity one: any additional eigenvector with eigenvalue d could be chosen orthogonal to the constants, contradicting the bound. This proves connectedness, and the absence of −d proves non-bipartiteness.'

import Mathlib

theorem RamanujanLiftTower136.Tower.connected_nonbipartite :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) → ∀ σ : ℝ, 0 ≤ σ → σ < d →
      (∀ w : V → ℝ, ∑ t, w t = 0 → |∑ t, w t * ∑ j, w (f j t)| ≤ σ * ∑ t, w t ^ 2) →
      (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = d * h t) → ∀ s t, h s = h t) ∧
      (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = -(d * h t)) → h = 0) := by sorry
