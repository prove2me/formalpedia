-- Prove2me | Theorems.hex_94.hex_03.Thm_IsingPottsLadderV4_os_multitime_factorization_and_positivity
-- name    : IsingPottsLadderV4.os_multitime_factorization_and_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:16.386407+00:00
-- url     : https://prove2.me/theorems/9403851a-1bbb-50b4-806c-725b2b860576
-- title:
--   Os multitime factorization and positivity: Theorem 2a (Exact Multi-Time Markov-Boundary Factorization & OS Reflection Positivity):
-- statement:
--   Theorem 2a (Exact Multi-Time Markov-Boundary Factorization & OS Reflection Positivity):
--       For EVERY `M = 2^T`, EVERY positive-time Boltzmann weight `Wplus`, and ALL observables `F, G`:
--       1. `<F, Θ G>_OS = Phi_T(F)(false) * Phi_T(G)(false) + Phi_T(F)(true) * Phi_T(G)(true)`.
--       2. `<F, Θ F>_OS = Phi_T(F)(false)^2 + Phi_T(F)(true)^2 >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.os_multitime_factorization_and_positivity` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L401-L421

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.os_multitime_factorization_and_positivity (Wplus F G : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true ∧
    0 ≤ osPairing Wplus F F M := by sorry
