-- Prove2me | Theorems.hex_b8.hex_31.Thm_ProperEqExtensive_Sec1_hypercube_mass_shift
-- name    : ProperEqExtensive.Sec1.hypercube_mass_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:06:41.189384+00:00
-- url     : https://prove2.me/theorems/b8316377-dd83-5179-998e-8172dfb566fc
-- title:
--   Hypercube mass shifting along $e_A = \mathbf 0 + \sum_{i\in A}(e_i-\mathbf 0)$ preserves mass and mean
-- statement:
--   This is the mass-shifting observation behind the hypercube proper best response in the introduction of the source.
--
--   Identify each vertex of the hypercube $S=\{0,1\}^d$ with a set $A\subseteq[d]$, writing $e_A$ for the indicator vector of $A$, $e_i=e_{\{i\}}$ and $\mathbf 0=e_\emptyset$. The vertices satisfy the affine relation
--   $$
--   e_A=\mathbf 0+\sum_{i\in A}(e_i-\mathbf 0).
--   $$
--   Start from the distribution that puts mass $x[i]$ on $e_i$ and the remaining mass on $\mathbf 0$. For every set $A$ with $|A|\ge 2$, shift an amount $\eta_A\in\mathbb R$ along this relation: add $\eta_A$ to $e_A$, remove $\eta_A$ from each $e_i$ with $i\in A$, and add $(|A|-1)\eta_A$ to $\mathbf 0$. The resulting weights are
--   $$
--   \lambda(e_A)=\begin{cases}\eta_A, & |A|\ge 2,\\[2pt] x[i]-\displaystyle\sum_{B\ni i,\ |B|\ge2}\eta_B, & A=\{i\},\\[2pt] 1-\displaystyle\sum_{i}x[i]+\sum_{|B|\ge 2}(|B|-1)\,\eta_B, & A=\emptyset.\end{cases}
--   $$
--
--   **Claim.** For all $x\in\mathbb R^d$ and all shifts $(\eta_A)$:
--
--   1. the total mass is unchanged: $\sum_{A\subseteq[d]}\lambda(e_A)=1$;
--   2. the expectation is unchanged: $\sum_{A}\lambda(e_A)\,e_A=x$, that is, $\sum_{A\ni k}\lambda(e_A)=x[k]$ for every coordinate $k$;
--   3. if all utilities are nonpositive, $u[k]\le 0$ for all $k$, then $e_A$ has weakly worse utility than $e_i$ for every $i\in A$:
--   $$
--   \langle u,e_A\rangle=\sum_{k\in A}u[k]\le u[i]=\langle u,e_i\rangle .
--   $$
--
--   The source uses these facts to make the distribution full-support and sorted by utility without moving its mean $x=(\hat\epsilon,\hat\epsilon^2,\dots,\hat\epsilon^d)$. Item 3 shows that the only constraint on the mass of $e_A$ in the $\epsilon$-proper condition is relative to the vertices $e_i$, $i \in A$.
--
--   **Formalization Note** Vertices are indexed by `Finset (Fin d)`, and the weights are given by an arbitrary function `lam` satisfying the displayed formula (hypothesis `hlam`). The signs of the weights are not asserted: choosing $\eta$ small enough to keep them nonnegative is a separate step.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', PDF pp. 4-5: distribution lambda with mass x[i] on e_i, the affine relation e_A = 0 + sum_{i in A}(e_i - 0), and 'Notice that e_A has weakly worse utility than e_i for every i in A' (under u[d] <= ... <= u[1] <= 0).

import Mathlib

namespace ProperEqExtensive.Sec1

theorem hypercube_mass_shift (d : ℕ) (x : Fin d → ℝ) (η : Finset (Fin d) → ℝ)
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B) - x i
            else 0)
        + (if A = ∅ then
            1 - ∑ i, x i + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    (∑ A, lam A = 1) ∧ (∀ k, ∑ A, lam A * (if k ∈ A then 1 else 0) = x k) ∧
      ∀ u : Fin d → ℝ, (∀ k, u k ≤ 0) → ∀ A : Finset (Fin d), ∀ i ∈ A, ∑ k ∈ A, u k ≤ u i := by sorry

end ProperEqExtensive.Sec1
