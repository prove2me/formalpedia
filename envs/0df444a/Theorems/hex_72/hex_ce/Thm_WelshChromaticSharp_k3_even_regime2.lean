-- Prove2me | Theorems.hex_72.hex_ce.Thm_WelshChromaticSharp_k3_even_regime2
-- name    : WelshChromaticSharp.k3_even_regime2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:05:09.461991+00:00
-- url     : https://prove2.me/theorems/72ced7bb-18d4-50ab-80a3-ec910e005811
-- title:
--   K3 even regime2 (ARR-2026-28RSMA452B9F4V5T)
-- statement:
--   Formalized theorem `WelshChromaticSharp.k3_even_regime2` from **Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and Exact Complete Bipartite Classification for Zhang-Dong's Problem 6** (`ARR-2026-28RSMA452B9F4V5T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WelshChromaticSharp.lean` (`ARR-2026-28RSMA452B9F4V5T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and E", AIRR.SCIENCE record ARR-2026-28RSMA452B9F4V5T, https://airr.science/papers/ARR-2026-28RSMA452B9F4V5T/ (DOI: 10.5281/zenodo.24731708) — lean/WelshChromaticSharp.lean#L2514-L2933

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem WelshChromaticSharp.k3_even_regime2 (k a b : Nat) (hk : 2 ≤ k) (hb : 0 < b)
    (hba : b ≤ a) (ha2b : a ≤ 2 * b) :
    K3mRedMinus (2 * k) a b * K3mRedPlus (2 * k) a b < K3mRed0 (2 * k) a b ^ 2 := by sorry
