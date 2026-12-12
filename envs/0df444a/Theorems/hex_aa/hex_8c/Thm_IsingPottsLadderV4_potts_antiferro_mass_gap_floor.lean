-- Prove2me | Theorems.hex_aa.hex_8c.Thm_IsingPottsLadderV4_potts_antiferro_mass_gap_floor
-- name    : IsingPottsLadderV4.potts_antiferro_mass_gap_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:40.822534+00:00
-- url     : https://prove2.me/theorems/aa8cbc82-cb54-5e7c-8ccf-9c5e68b742a3
-- title:
--   Potts antiferro mass gap floor: Theorem 3d (Universal Antiferromagnetic Mass-Gap Floor for ALL `q >= 3` vs. `q = 2` Collapse):
-- statement:
--   Theorem 3d (Universal Antiferromagnetic Mass-Gap Floor for ALL `q >= 3` vs. `q = 2` Collapse):
--       For EVERY `q >= 3` and ALL `0 < a < b` (`β < 0`):
--       `(q - 1) * (b - a) < a + (q - 1) * b` and `2 * (b - a) < a + (q - 1) * b`,
--       while for `q = 2` whenever `3 * a < b`, `a + b < 2 * (b - a)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.potts_antiferro_mass_gap_floor` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L782-L803

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.potts_antiferro_mass_gap_floor (q : Nat) (hq : 3 ≤ q) (a b : Int) (ha : 0 < a) (hab : a < b) :
    let lam0 := a + ((q : Int) - 1) * b
    let absLam1 := b - a
    0 < lam0 ∧
    0 < absLam1 ∧
    ((q : Int) - 1) * absLam1 < lam0 ∧
    2 * absLam1 < lam0 ∧
    (3 * a < b → a + b < 2 * (b - a)) := by sorry
