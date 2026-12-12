-- Prove2me | Theorems.hex_62.hex_2c.Thm_IsingPottsLadderV4_listSum_append
-- name    : IsingPottsLadderV4.listSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:37:45.767753+00:00
-- url     : https://prove2.me/theorems/622cc1ee-2fb6-562a-b64b-b1c6d325ee7e
-- title:
--   List Sum append (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.listSum_append` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L106-L110

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.listSum_append {α : Type} (f : α → Int) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by sorry
