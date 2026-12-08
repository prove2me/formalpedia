-- Prove2me | Theorems.hex_8e.hex_91.Thm_NestedCollisionTS_theorem_1_2
-- name    : NestedCollisionTS.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:14.250327+00:00
-- url     : https://prove2.me/theorems/8e91ae6b-c094-5d41-9bc4-ff1de13d432d
-- title:
--   Theorem 1.2 — quantum separation instance: 4-Nested Collision Finding with G : [M]⁴ → [N] needs S^{5/2} T = Ω(N^{0.35})
-- statement:
--   **Theorem 1.2** (arXiv:2602.23763v3, p. 4; separation between space-bounded and unbounded quantum computation). Every quantum algorithm that solves 4-Nested Collision Finding with oracles $H:[M]\to[N]$ and $G:[M]^4\to[N]$, using space $S$ and $T$ queries, satisfies $S^{5/2}T=\Omega(N^{0.35})$, provided $S=\Omega(\log N)$ and $S=O(N^{1/45})$.
--
--   Lean: $N=N_0=2^n$ and $M\le N^{c_M}$, every target distribution, and the constants are read as in Theorem 10.3.
--
--   Differences from the source:
--   - encoding: "constant probability", "S = Ω(log N)", "S = O(N^a)", "M, N₀ polynomials of N" and the Ω of the conclusion → p, c_lo, c_hi, c_M, c_0 universally quantified first; the Ω constant c > 0 and a threshold N_* existential after them, independent of N, M, N₀, S, T, the target and the algorithm; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1); same instances
--   - generalization: space S = the S qubits of XUW; between queries a unitary across XUW and a fresh ancilla A_t that is then discarded (p. 52); a final computational-basis measurement of XUW → a working register Q with |Q| ≤ 2^S; between queries any quantum channel (Kraus operators) on Q; each query reads x and u from Q through a port Q ≃ (X × U × W) ⊕ Z (identity on ill-formed queries); output decoded from the final measurement of Q; reason: an S-qubit register is Q = {0,1}^S and fresh-ancilla-unitary-discard steps are exactly channels (Stinespring); the model contains the paper's algorithms
--   - reading: G : [M⁴] → [N] → G : [M]⁴ → [N]; reason: Definition 6.1 has G : [M]^ℓ → [N₀]; [M^ℓ] is read as [M]^ℓ (notation, BRIEF pitfall)
--   - reading: the introduction's informal problem (two distinct ordered ℓ-tuples in [M]^ℓ of H-sum 0, p. 4) → the formal ℓ-Nested Collision Finding of Definition 6.1 (two different valid tuples x₁ < ⋯ < x_ℓ, H-sum y, y ← 𝒟 given to the algorithm), for every target distribution 𝒟; reason: the introduction says the problem may be strengthened to any fixed or random y and defines it with sum 0 only "for simplicity"; Section 6 (p. 26) formalizes the problem as Definition 6.1, and Theorems 10.1/10.3, of which these are instances, are stated and proved for it
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
--   - encoding: N = 2^n, N₀ = 2^{n₀} for the quantum oracles (pp. 14, 53) → H : Fin M → Fin (2^n), G : (Fin ℓ → Fin M) → Fin (2^{n₀}), xor and ⟨·,·⟩ through BitVec; reason: the paper's convention; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 1.2, p. 4

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 1.2** (arXiv:2602.23763v3, p. 4; separation between space-bounded and unbounded
quantum computation). Any quantum algorithm that solves 4-Nested Collision Finding with oracles
`H : [M] → [N]` and `G : [M]^4 → [N]`, with space `S` and `T` oracle queries, must satisfy
`S^{5/2} T = Ω(N^{0.35})` if `S = Ω(log N)` and `S = O(N^{1/45})`.

Here `N = N₀ = 2^n`, `M ≤ N^{c_M}`, every target distribution; the constants are read as in
Theorem 10.3. (The printed `G : [M^4] → [N]` is read as `[M]^4 → [N]`, the domain of
Definition 6.1.) -/
theorem theorem_1_2 (p cM clo chi : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hcM : 0 < cM)
    (hclo : 0 < clo) (hchi : 0 < chi) :
    ∃ c : ℝ, 0 < c ∧ ∃ Nstar : ℕ, ∀ n M : ℕ, Nstar ≤ 2 ^ n →
      (M : ℝ) ≤ ((2 : ℝ) ^ n) ^ cM →
      ∀ D : Fin (2 ^ n) → ℝ, IsDistribution D →
      ∀ S T : ℕ, clo * Real.log ((2 : ℝ) ^ n) ≤ S →
        (S : ℝ) ≤ chi * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 45) →
      ∀ A : QAlg M 4 n n, A.SpaceAtMost S → A.QueriesAtMost T → p ≤ A.success D →
        c * ((2 : ℝ) ^ n) ^ ((7 : ℝ) / 20) ≤ (S : ℝ) ^ ((5 : ℝ) / 2) * T := by sorry

end NestedCollisionTS
