-- Prove2me | Theorems.hex_cb.hex_67.Thm_IsingPottsLadderV4_listSum_flatMap
-- name    : IsingPottsLadderV4.listSum_flatMap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:46.582658+00:00
-- url     : https://prove2.me/theorems/cb67593a-1b1b-550a-917c-c4af02cc5bf5
-- title:
--   List Sum flat Map (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.listSum_flatMap` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L124-L128

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.listSum_flatMap {α β : Type} (f : β → Int) (g : α → List β) (xs : List α) :
    listSum f (xs.flatMap g) = listSum (fun x => listSum f (g x)) xs := by sorry
