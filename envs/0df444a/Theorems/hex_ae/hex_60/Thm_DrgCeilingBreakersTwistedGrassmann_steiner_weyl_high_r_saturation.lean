-- Prove2me | Theorems.hex_ae.hex_60.Thm_DrgCeilingBreakersTwistedGrassmann_steiner_weyl_high_r_saturation
-- name    : DrgCeilingBreakersTwistedGrassmann.steiner_weyl_high_r_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:26:03.603948+00:00
-- url     : https://prove2.me/theorems/ae6069a5-c755-5760-b581-ab4f68a93a15
-- title:
--   Steiner weyl high r saturation
-- statement:
--   ============================================================================ THEOREM 7: Steiner S(2, K, V) — Weyl High-r Regime (r >= K^2 - 2K + 1) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.steiner_weyl_high_r_saturation` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L208-L228

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.steiner_weyl_high_r_saturation (K r : Int) (hK : K ≥ 2) (hr_lo : r ≥ K + 1)
    (hr : r ≥ K * K - 2 * K + 1) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    let x_hi := K * K - 2 * K
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * K * (r - 1) * (K * K - 2 * K + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by sorry
