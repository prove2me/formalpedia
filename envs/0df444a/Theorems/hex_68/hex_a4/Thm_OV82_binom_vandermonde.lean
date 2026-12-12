-- Prove2me | Theorems.hex_68.hex_a4.Thm_OV82_binom_vandermonde
-- name    : OV82.binom_vandermonde
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:13.674802+00:00
-- url     : https://prove2.me/theorems/68a473c8-a400-5da3-9065-69ec28217851
-- title:
--   Binom vandermonde: Vandermonde convolution identity:
-- statement:
--   Vandermonde convolution identity:
--   `C(n + m, k) = ∑_{j=0}^k C(n, j) * C(m, k - j)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_vandermonde` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L195-L237

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_vandermonde (n m k : Nat) :
    binom (n + m) k = sumRangeNat (fun j => binom n j * binom m (k - j)) k := by sorry
