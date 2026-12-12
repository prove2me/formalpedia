-- Prove2me | Theorems.hex_55.hex_7c.Thm_IsingPottsLadderV4_potts_exact_spectrum
-- name    : IsingPottsLadderV4.potts_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:32.730567+00:00
-- url     : https://prove2.me/theorems/557cebf7-2680-5b69-85e5-f3a744a62bf2
-- title:
--   Potts exact spectrum: Theorem 3b (Exact Eigen-Decomposition of Arbitrary-Rank `q`-State Potts Transfer Matrix):
-- statement:
--   Theorem 3b (Exact Eigen-Decomposition of Arbitrary-Rank `q`-State Potts Transfer Matrix):
--       For EVERY `q >= 1`, arbitrary weights `a, b : Int`, and EVERY `i < q`:
--       1. Constant vector `1` is an exact eigenvector with eigenvalue `λ_0 = a + (q - 1) * b`.
--       2. EVERY zero-sum vector (`∑_{j<q} v_j = 0`) is an exact eigenvector with eigenvalue `λ_1 = a - b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.potts_exact_spectrum` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L622-L667

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.potts_exact_spectrum (q : Nat) (a b : Int) :
    (∀ i, i < q → pottsApply q a b (fun _ => 1) i = a + ((q : Int) - 1) * b) ∧
    (∀ v : Nat → Int, sumFin v q = 0 → ∀ i, i < q → pottsApply q a b v i = (a - b) * v i) := by sorry
