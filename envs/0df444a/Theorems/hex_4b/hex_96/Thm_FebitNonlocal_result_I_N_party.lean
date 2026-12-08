-- Prove2me | Theorems.hex_4b.hex_96.Thm_FebitNonlocal_result_I_N_party
-- name    : FebitNonlocal.result_I_N_party
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:23.969235+00:00
-- url     : https://prove2.me/theorems/4b96248a-2d5b-5887-b49c-da5c4b47a0c3
-- title:
--   Result (Supplemental Material I) — for every $N\ge3$ no local Q-QIT strategy reproduces the fermionic distributions of all $N$-party and $(N-1)$-party loops
-- statement:
--   Let $N\ge3$. In the $N$-party rewiring game each party $A_\theta$ prepares the single-fermion state (B.4) and sends one half to the referee; the referee realizes any directed loop through all $N$ parties (any cyclic order) or any directed loop through $N-1$ parties (the excluded party receiving back its own half); each party measures (B.6), party $A_1$ with the coefficients (B.17) and every other party with (B.18). No local Q-QIT strategy — independently prepared pure states on Hilbert spaces of arbitrary dimension (distinguishable particles, bosons or qubits) and projective measurements that depend on the input and on the sender of the received half but not on the loop — reproduces the exact fermionic distributions $P^l_f$ for all $N$-party loops and all $(N-1)$-party loops simultaneously.
--
--   Differences from the source:
--   - reading: "local Q-QIT strategy, that is, a strategy based on distinguishable particles, bosons, or qubits" → `LocalQStrategy N` with `IsValid`: pure product states, PVMs depending on input and sender, never on the wiring; reason: the model of Sections A.1 and G (p. 38), as in Theorem B.3
--   - generalization: local Hilbert spaces C^{d} or separable infinite-dimensional → ℓ²(ι) for an arbitrary index type ι (any dimension); reason: a nonexistence statement over more strategies; finite and separable spaces are ℓ²(Fin d), ℓ²(ℕ)
--   - encoding: all directed N-party loops and (N−1)-party loops → permutations σ of the parties with cycle type {N} or {N − 1} (`wiringsN N`); reason: an (N−1)-cycle fixes exactly the excluded party, which receives its own half
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: fermionic Fock space of the modes α_R, α_L, β_R, β_L, γ_R, γ_L with CAR (A.12), wedge-product state (E.1), even local projectors (B.6) → Jordan–Wigner matrices on configurations Fin (2N) → Bool, mode order 0_R < 0_L < 1_R < ⋯ (`ann`, `cre`, `numOp`, `fermiState`, `fermiProj`); P^σ_f(a|x) = Re (ψ| Π₀ ⋯ Π_{N-1} |ψ); reason: the Jordan–Wigner matrices satisfy the CAR; every local projector is even, so P_f does not depend on the mode order (checked numerically, numerics/check2.py)
-- source:
--   arXiv:2606.12363v1, Supplemental Material I, p. 47

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion

universe u

namespace FebitNonlocal

/-- **Generalization to `N` parties** (Supplemental Material I, arXiv:2606.12363v1, p. 47). For
every `N ≥ 3`, no local Q-QIT strategy (distinguishable particles, bosons or qubits) reproduces
the exact fermionic distributions of the `N`-party rewiring game, with party `A₁` using the
coefficients (B.17) and the others (B.18), simultaneously for all directed `N`-party loops and all
directed `(N-1)`-party loops (the excluded party receiving back its own half). -/
theorem result_I_N_party (N : ℕ) (hN : 3 ≤ N) :
    ¬ ∃ S : LocalQStrategy.{u} N, S.IsValid ∧
      ∀ σ ∈ wiringsN N, ∀ (a : Fin N → Outcome) (x : Fin N → Fin 2),
        S.prob σ a x = fermiProb (paperCoeffs N) σ a x := by sorry

end FebitNonlocal
