-- Prove2me | Theorems.hex_84.hex_eb.Thm_IsingPottsLadderV4_listSum_natStates
-- name    : IsingPottsLadderV4.listSum_natStates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:58.103899+00:00
-- url     : https://prove2.me/theorems/84ebb5a4-9397-5c4d-a11a-5bf70304f40a
-- title:
--   List Sum nat States (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.listSum_natStates` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L581-L587

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.listSum_natStates (f : Nat → Int) (m : Nat) :
    listSum f (natStates m) = sumFin f m := by sorry
