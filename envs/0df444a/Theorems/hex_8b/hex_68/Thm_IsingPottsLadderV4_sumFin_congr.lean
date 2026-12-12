-- Prove2me | Theorems.hex_8b.hex_68.Thm_IsingPottsLadderV4_sumFin_congr
-- name    : IsingPottsLadderV4.sumFin_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:37:37.914999+00:00
-- url     : https://prove2.me/theorems/8b6893d1-5bb9-5ee4-a747-bf29b68c0615
-- title:
--   Sum Fin congr (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.sumFin_congr` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L74-L80

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.sumFin_congr (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumFin f m = sumFin g m := by sorry
