-- Prove2me | Theorems.hex_a9.hex_1a.Thm_OV82_binom_adj_ratio
-- name    : OV82.binom_adj_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:07.480402+00:00
-- url     : https://prove2.me/theorems/a91aa2f4-2fdb-562c-8603-5bfcd41a3667
-- title:
--   Binom adj ratio: Standard adjacent ratio identity `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)` for `k ≤ n`
-- statement:
--   Standard adjacent ratio identity `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)` for `k ≤ n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_adj_ratio` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L126-L164

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_adj_ratio (n k : Nat) (h : k ≤ n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by sorry
