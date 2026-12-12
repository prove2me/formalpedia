-- Prove2me | Theorems.hex_87.hex_ce.Thm_IsingPottsLadderV4_sumFin_scale
-- name    : IsingPottsLadderV4.sumFin_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:37:29.65463+00:00
-- url     : https://prove2.me/theorems/87ce0983-5a81-562d-a469-a78c3efa163c
-- title:
--   Sum Fin scale (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.sumFin_scale` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L68-L72

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.sumFin_scale (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by sorry
