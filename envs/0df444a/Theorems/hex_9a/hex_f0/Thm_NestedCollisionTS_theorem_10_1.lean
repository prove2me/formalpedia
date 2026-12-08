-- Prove2me | Theorems.hex_9a.hex_f0.Thm_NestedCollisionTS_theorem_10_1
-- name    : NestedCollisionTS.theorem_10_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:41.986483+00:00
-- url     : https://prove2.me/theorems/9af03542-15e6-5323-9f85-a2be61c7fa49
-- title:
--   Theorem 10.1 — classical time-space lower bound S^{(ℓ²−1)/(2ℓ)} T = Ω(N^{1/(2ℓ)} N₀^{1/2}) for ℓ-Nested Collision Finding
-- statement:
--   **Theorem 10.1** (arXiv:2602.23763v3, p. 63; = Theorem 1.3). Let $\ell\ge2$. Every classical algorithm that solves $\ell$-Nested Collision Finding with constant probability, using space $S$ and $T$ queries, satisfies $S^{(\ell^2-1)/(2\ell)}T=\Omega(N^{1/(2\ell)}N_0^{1/2})$, provided $S=\Omega(\log N)$ and $S=O(N^{1/(\ell^2-1)})$.
--
--   Lean: $p\in(0,1]$ and $c_M,c_0,c_{lo},c_{hi}>0$ are fixed first. Then there are $c>0$ and $N_*$ such that for every $N\ge N_*$, $M\le N^{c_M}$, $N_0\le N^{c_0}$, every target distribution, every $S$ with $c_{lo}\log N\le S\le c_{hi}N^{1/(\ell^2-1)}$ and every classical algorithm with at most $2^S$ states, at most $T$ queries and success at least $p$: $c\,N^{1/(2\ell)}N_0^{1/2}\le S^{(\ell^2-1)/(2\ell)}T$.
--
--   Differences from the source:
--   - encoding: "constant probability", "S = Ω(log N)", "S = O(N^a)", "M, N₀ polynomials of N" and the Ω of the conclusion → p, c_lo, c_hi, c_M, c_0 universally quantified first; the Ω constant c > 0 and a threshold N_* existential after them, independent of N, M, N₀, S, T, the target and the algorithm; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1); same instances
--   - reading: classical algorithm with space S (the paper does not define the model) → at most 2^S states between steps, randomized computationally unbounded transitions, each query reads its address from the state and stores the answer in the state; output decoded from the final state; reason: standard branching-program model (BRIEF standing assumption 5)
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 10.1, p. 63

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 10.1** (arXiv:2602.23763v3, p. 63; = Theorem 1.3, p. 5). For `ℓ ≥ 2`, any classical
algorithm that solves `ℓ`-Nested Collision Finding (Definition 6.1) with constant probability,
with space `S` and `T` oracle queries, satisfies `S^{(ℓ²-1)/(2ℓ)} T = Ω(N^{1/(2ℓ)} N₀^{1/2})` if
`S = Ω(log N)` and `S = O(N^{1/(ℓ²-1)})`.

Asymptotic reading as for Theorem 10.3: `p ∈ (0,1]`, `c_M`, `c₀`, `c_lo`, `c_hi` are fixed first; `c > 0` and
`N_*` depend only on them and `ℓ`. The classical space is `S` bits (at most `2^S` states between
steps); transitions are randomized and unbounded. -/
theorem theorem_10_1 (l : ℕ) (hl : 2 ≤ l) (p cM c0 clo chi : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hcM : 0 < cM) (hc0 : 0 < c0) (hclo : 0 < clo) (hchi : 0 < chi) :
    ∃ c : ℝ, 0 < c ∧ ∃ Nstar : ℕ, ∀ (N N0 M : ℕ) [NeZero N], Nstar ≤ N →
      (M : ℝ) ≤ (N : ℝ) ^ cM → (N0 : ℝ) ≤ (N : ℝ) ^ c0 →
      ∀ D : Fin N → ℝ, IsDistribution D →
      ∀ S T : ℕ, clo * Real.log N ≤ S →
        (S : ℝ) ≤ chi * (N : ℝ) ^ ((1 : ℝ) / ((l : ℝ) ^ 2 - 1)) →
      ∀ A : CAlg M N l N0, A.SpaceAtMost S → A.QueriesAtMost T → p ≤ A.success D →
        c * (N : ℝ) ^ ((1 : ℝ) / (2 * l)) * (N0 : ℝ) ^ ((1 : ℝ) / 2) ≤
          (S : ℝ) ^ (((l : ℝ) ^ 2 - 1) / (2 * l)) * T := by sorry

end NestedCollisionTS
