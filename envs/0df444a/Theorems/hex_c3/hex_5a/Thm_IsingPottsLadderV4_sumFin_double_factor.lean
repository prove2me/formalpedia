-- Prove2me | Theorems.hex_c3.hex_5a.Thm_IsingPottsLadderV4_sumFin_double_factor
-- name    : IsingPottsLadderV4.sumFin_double_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:40.301923+00:00
-- url     : https://prove2.me/theorems/c35a15ca-c25e-52a8-9e31-31e5bb0e90d9
-- title:
--   Sum Fin double factor (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.sumFin_double_factor` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L82-L99

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.sumFin_double_factor (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by sorry
