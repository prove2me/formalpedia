-- Prove2me | Theorems.hex_89.hex_34.Thm_NestedCollisionTS_theorem_10_3
-- name    : NestedCollisionTS.theorem_10_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:05.961979+00:00
-- url     : https://prove2.me/theorems/89349905-743a-59f9-805c-8eaee2a8fbd4
-- title:
--   Theorem 10.3 — quantum time-space lower bound S^{(ℓ+1)/2} T = Ω(N^{1/(2(ℓ+1))} N₀^{1/4}) for ℓ-Nested Collision Finding
-- statement:
--   **Theorem 10.3** (arXiv:2602.23763v3, p. 64; = Theorem 1.1). Let $\ell\ge2$. Every quantum algorithm that solves $\ell$-Nested Collision Finding with constant probability, using space $S$ and $T$ oracle queries, satisfies $S^{(\ell+1)/2}T=\Omega(N^{1/(2(\ell+1))}N_0^{1/4})$, provided $S=\Omega(\log N)$ and $S=O(N^{1/((\ell+1)(2\ell+1))})$.
--
--   Lean: $p\in(0,1]$ and $c_M,c_0,c_{lo},c_{hi}>0$ are fixed first. Then there are $c>0$ and $N_*$ with the following property. Take any $N=2^n\ge N_*$, $M\le N^{c_M}$, $N_0=2^{n_0}\le N^{c_0}$, any target distribution and any $S$ with $c_{lo}\log N\le S\le c_{hi}N^{1/((\ell+1)(2\ell+1))}$. Then every quantum algorithm with space $S$, at most $T$ queries to $H$ and $G$ and success at least $p$ satisfies $c\,N^{1/(2(\ell+1))}N_0^{1/4}\le S^{(\ell+1)/2}T$. The bound is the printed $\Omega$; the proof, (14)-(16), reaches it up to a factor $\log N_0$ (see the mission description).
--
--   Differences from the source:
--   - encoding: "constant probability", "S = Ω(log N)", "S = O(N^a)", "M, N₀ polynomials of N" and the Ω of the conclusion → p, c_lo, c_hi, c_M, c_0 universally quantified first; the Ω constant c > 0 and a threshold N_* existential after them, independent of N, M, N₀, S, T, the target and the algorithm; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1); same instances
--   - generalization: space S = the S qubits of XUW; between queries a unitary across XUW and a fresh ancilla A_t that is then discarded (p. 52); a final computational-basis measurement of XUW → a working register Q with |Q| ≤ 2^S; between queries any quantum channel (Kraus operators) on Q; each query reads x and u from Q through a port Q ≃ (X × U × W) ⊕ Z (identity on ill-formed queries); output decoded from the final measurement of Q; reason: an S-qubit register is Q = {0,1}^S and fresh-ancilla-unitary-discard steps are exactly channels (Stinespring); the model contains the paper's algorithms
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
--   - encoding: N = 2^n, N₀ = 2^{n₀} for the quantum oracles (pp. 14, 53) → H : Fin M → Fin (2^n), G : (Fin ℓ → Fin M) → Fin (2^{n₀}), xor and ⟨·,·⟩ through BitVec; reason: the paper's convention; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 10.3, p. 64

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 10.3** (arXiv:2602.23763v3, p. 64; = Theorem 1.1, p. 4). For `ℓ ≥ 2`, any quantum
algorithm that solves `ℓ`-Nested Collision Finding (Definition 6.1) with constant probability,
with space `S` and `T` oracle queries, satisfies
`S^{(ℓ+1)/2} T = Ω(N^{1/(2(ℓ+1))} N₀^{1/4})` if `S = Ω(log N)` and `S = O(N^{1/((ℓ+1)(2ℓ+1))})`.

Asymptotic reading: for every success probability `p ∈ (0,1]` and all constants `c_M, c₀` (`M ≤ N^{c_M}`,
`N₀ ≤ N^{c₀}`: `M`, `N₀` polynomials of `N`) and `c_lo, c_hi` (`c_lo log N ≤ S ≤ c_hi N^{1/((ℓ+1)(2ℓ+1))}`)
there are `c > 0` and `N_*` such that the bound holds with constant `c` for every `N = 2^n ≥ N_*`,
every target distribution, every such `S` and every algorithm. `N = 2^n`, `N₀ = 2^{n₀}`. -/
theorem theorem_10_3 (l : ℕ) (hl : 2 ≤ l) (p cM c0 clo chi : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hcM : 0 < cM) (hc0 : 0 < c0) (hclo : 0 < clo) (hchi : 0 < chi) :
    ∃ c : ℝ, 0 < c ∧ ∃ Nstar : ℕ, ∀ n n0 M : ℕ, Nstar ≤ 2 ^ n →
      (M : ℝ) ≤ ((2 : ℝ) ^ n) ^ cM → (2 : ℝ) ^ n0 ≤ ((2 : ℝ) ^ n) ^ c0 →
      ∀ D : Fin (2 ^ n) → ℝ, IsDistribution D →
      ∀ S T : ℕ, clo * Real.log ((2 : ℝ) ^ n) ≤ S →
        (S : ℝ) ≤ chi * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (((l : ℝ) + 1) * (2 * l + 1))) →
      ∀ A : QAlg M l n n0, A.SpaceAtMost S → A.QueriesAtMost T → p ≤ A.success D →
        c * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (2 * ((l : ℝ) + 1))) * ((2 : ℝ) ^ n0) ^ ((1 : ℝ) / 4) ≤
          (S : ℝ) ^ (((l : ℝ) + 1) / 2) * T := by sorry

end NestedCollisionTS
