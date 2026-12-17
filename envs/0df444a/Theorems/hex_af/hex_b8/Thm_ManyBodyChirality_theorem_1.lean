-- Prove2me | Theorems.hex_af.hex_b8.Thm_ManyBodyChirality_theorem_1
-- name    : ManyBodyChirality.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:27.537426+00:00
-- url     : https://prove2.me/theorems/afb86963-9011-5d06-9347-49af4d2e9f46
-- title:
--   Theorem 1 — mirror invariance of $\mathbb Z_d^{(k)}$
-- statement:
--   Let $d\ge1$ and let $k$ be coprime to $d$. The $\mathbb Z_d^{(k)}$ anyon theory is isomorphic to its complex conjugate $\mathbb Z_d^{(-k)}$ if and only if
--   $$d=\prod_jp_j^{m_j}\qquad\text{or}\qquad d=2\prod_jp_j^{m_j},$$
--   where the $p_j$ are odd primes with $p_j\equiv1\pmod 4$ (empty products allowed, so $d=1,2$ qualify).
--
--   By Theorem 2 this is exactly the list of $d$ for which the honeycomb state is not LO-chiral.
--
--   Differences from the source: none.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 20, Theorem 1, eq. (51)

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Theorem 1 (Mirror invariance)** (arXiv:2606.20472v1, p. 20, eq. (51)). For `d ≥ 1` and `k`
coprime to `d`, `A_d^{(k)} ≃ A_d^{(-k)}` if and only if `d = ∏_j p_j^{m_j}` or `d = 2 ∏_j p_j^{m_j}`
with every `p_j` an odd prime, `p_j ≡ 1 (mod 4)` (empty products allowed). -/
theorem theorem_1 (d : ℕ) (hd : 0 < d) (k : ℤ) (hk : Int.gcd k d = 1) :
    (Zkd d k).Iso (Zkd d (-k)) ↔
      ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
        (d = ∏ p ∈ S, p ^ e p ∨ d = 2 * ∏ p ∈ S, p ^ e p) := by sorry

end ManyBodyChirality
