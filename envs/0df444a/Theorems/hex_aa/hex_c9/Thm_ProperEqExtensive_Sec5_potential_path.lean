-- Prove2me | Theorems.hex_aa.hex_c9.Thm_ProperEqExtensive_Sec5_potential_path
-- name    : ProperEqExtensive.Sec5.potential_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:10:21.119915+00:00
-- url     : https://prove2.me/theorems/aac9c3d0-9506-5bae-b96e-3e69f9c65725
-- title:
--   Potential differences from utilities along a deviation path
-- statement:
--   In an exact potential game, potential differences can be computed from utilities alone, along a path of $n$ unilateral deviations.
--
--   Let $n$ players $0,\dots,n-1$ have strategy sets $A_i$. Let $u_i$ and $\Phi$ take values in an abelian group $M$ (for example $\mathbb R$, or polynomials in a symbolic $\epsilon$), and satisfy the exact-potential identity
--
--   $$
--   u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)\qquad\text{for all } i,\ s,\ a .
--   $$
--
--   For profiles $s,s^0$ and $0\le k\le n$, let $s^{(k)}$ be the hybrid profile that agrees with $s$ on players $j<k$ and with $s^0$ on players $j\ge k$. **Claim.**
--
--   $$
--   \Phi(s)-\Phi(s^0)=\sum_{k=0}^{n-1}\Big(u_k\big(s^{(k+1)}\big)-u_k\big(s^{(k)}\big)\Big).
--   $$
--
--   In the local-search proof of Theorem 5.7(3) (PLS membership for potential games), the cost of a state is its potential. Extensive-form games carry no explicit potential, only payoffs. This identity computes the cost, up to the constant $\Phi(s^0)$ of a fixed reference profile, from $n$ utility evaluations. Utilities of sequence-form or symbolic strategy profiles can be evaluated in polynomial time, so the cost function of the local search is efficiently computable.
--
--   **Formalization Note** The values lie in an arbitrary `AddCommGroup`, so the identity applies verbatim to the polynomial-valued symbolic games of `Sec5.symbolic_local_max_nash`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7(3) (PDF p. 18) via the local search framework of Anagnostides et al., arXiv:2511.03968 (potential as LocalOpt cost); standard path identity for exact potential games (Monderer-Shapley 1996, Lemma 2.7).

import Mathlib

namespace ProperEqExtensive.Sec5

theorem potential_path {n : ℕ} {A : Fin n → Type} {M : Type} [AddCommGroup M]
    (u : Fin n → (∀ i, A i) → M) (Φ : (∀ i, A i) → M)
    (hpot : ∀ i s a, u i (Function.update s i a) - u i s = Φ (Function.update s i a) - Φ s)
    (s s0 : ∀ i, A i) :
    Φ s - Φ s0 = ∑ k : Fin n,
      (u k (fun j => if (j : ℕ) < (k : ℕ) + 1 then s j else s0 j) -
        u k (fun j => if (j : ℕ) < (k : ℕ) then s j else s0 j)) := by sorry

end ProperEqExtensive.Sec5
