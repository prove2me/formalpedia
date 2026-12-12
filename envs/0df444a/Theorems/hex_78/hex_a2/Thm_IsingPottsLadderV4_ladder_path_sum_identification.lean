-- Prove2me | Theorems.hex_78.hex_a2.Thm_IsingPottsLadderV4_ladder_path_sum_identification
-- name    : IsingPottsLadderV4.ladder_path_sum_identification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:46.088701+00:00
-- url     : https://prove2.me/theorems/78a206c6-b9a9-5fb0-b232-7488a6856f61
-- title:
--   Ladder path sum identification: Theorem 4b (Truly Non-Circular `4^(n+1)` Ladder Path-Sum Identification):
-- statement:
--   Theorem 4b (Truly Non-Circular `4^(n+1)` Ladder Path-Sum Identification):
--       For EVERY `4×4` ladder bond kernel `K`, EVERY `n : Nat`, and boundary observables `f, g`,
--       the explicit microscopic sum of `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` over ALL `4^(n+1)`
--       ladder spin histories equals `<f, K^n g>`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.ladder_path_sum_identification` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L875-L896

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_path_sum_identification (K : Fin 4 → Fin 4 → Int) (f g : Fin 4 → Int) (n : Nat) :
    microscopicOpenPathSum fin4States K f g n =
      f 0 * mat4ApplyPow K g n 0 + f 1 * mat4ApplyPow K g n 1 +
      f 2 * mat4ApplyPow K g n 2 + f 3 * mat4ApplyPow K g n 3 := by sorry
