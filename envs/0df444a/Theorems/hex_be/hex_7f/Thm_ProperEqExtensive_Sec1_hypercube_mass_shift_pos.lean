-- Prove2me | Theorems.hex_be.hex_7f.Thm_ProperEqExtensive_Sec1_hypercube_mass_shift_pos
-- name    : ProperEqExtensive.Sec1.hypercube_mass_shift_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:28:39.566857+00:00
-- url     : https://prove2.me/theorems/be7f595a-b8ef-50eb-a1bb-d75041d68234
-- title:
--   Small hypercube mass shifts keep the distribution full-support
-- statement:
--   Small mass shifts keep the hypercube distribution full-support. This is the validity step of the hypercube proper best response construction in the introduction of the source.
--
--   Identify each vertex of $\{0,1\}^d$ with a set $A\subseteq[d]$ and write $e_A$ for its indicator vector. Fix $\hat\epsilon\in(0,\tfrac12]$ and the target point $x=(\hat\epsilon,\hat\epsilon^2,\dots,\hat\epsilon^d)$. Start from the distribution with mass $\hat\epsilon^{i}$ on $e_i$ and the rest on $\mathbf 0$. For every $A$ with $|A|\ge2$, shift an amount $\eta_A$ along the affine relation $e_A=\mathbf 0+\sum_{i\in A}(e_i-\mathbf 0)$. The resulting weights are
--   $$
--   \lambda(e_A)=\begin{cases}\eta_A, & |A|\ge 2,\\[2pt] \hat\epsilon^{\,i}-\displaystyle\sum_{B\ni i,\ |B|\ge2}\eta_B, & A=\{i\},\\[2pt] 1-\displaystyle\sum_{i=1}^d\hat\epsilon^{\,i}+\sum_{|B|\ge 2}(|B|-1)\,\eta_B, & A=\emptyset.\end{cases}
--   $$
--
--   **Claim.** Suppose every shift is positive and small compared with the mass of the singletons it draws from:
--   $$
--   0<\eta_A\le\frac{\hat\epsilon^{\,i}}{2^{d+1}}\qquad\text{for all } i\in A \quad(|A|\ge2).
--   $$
--   Then every vertex has strictly positive weight: $\lambda(e_A)>0$ for all $A\subseteq[d]$.
--
--   The same shift preserves total mass and mean (see the companion identity `Sec1.hypercube_mass_shift`). Together they show that $x$ is the mean of a full-support distribution on the hypercube. The source describes this step as adding mass "asymptotically smaller than $\hat\epsilon^{\max(A)}$" to $e_A$ "while maintaining the condition that $\lambda$ is a valid distribution".
--
--   **Formalization Note** Coordinates are indexed by `Fin d`, so coordinate $i$ (0-based) has mass $\hat\epsilon^{i+1}$. Since $\hat\epsilon\le1$, the condition for all $i\in A$ is equivalent to the bound with $i=\max A$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', PDF pp. 4-5: 'we can certainly make delta any number asymptotically smaller than eps^2 ... while maintaining the condition that lambda is a valid distribution', and 'add mass asymptotically smaller than eps^{max(A)} to e_A'.

import Mathlib

namespace ProperEqExtensive.Sec1

theorem hypercube_mass_shift_pos (d : ℕ) (e : ℝ) (he : 0 < e) (he2 : e ≤ 1 / 2)
    (η : Finset (Fin d) → ℝ)
    (hη : ∀ A : Finset (Fin d), 2 ≤ A.card → 0 < η A ∧ ∀ i ∈ A, η A ≤ e ^ ((i : ℕ) + 1) / 2 ^ (d + 1))
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B)
              - e ^ ((i : ℕ) + 1)
            else 0)
        + (if A = ∅ then
            1 - ∑ i : Fin d, e ^ ((i : ℕ) + 1) + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    ∀ A, 0 < lam A := by sorry

end ProperEqExtensive.Sec1
