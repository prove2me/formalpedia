-- Prove2me | Theorems.hex_b7.hex_00.Thm_IsingPottsLadderV4_sq_nonneg
-- name    : IsingPottsLadderV4.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:36:55.244412+00:00
-- url     : https://prove2.me/theorems/b7004dfa-2e07-565e-8efc-7a8e903d62b1
-- title:
--   Sq nonneg (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.sq_nonneg` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L30-L36

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
