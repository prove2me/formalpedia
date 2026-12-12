-- Prove2me | Theorems.hex_a4.hex_78.Thm_OV82_composite_mod3_3weight_identity
-- name    : OV82.composite_mod3_3weight_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:06.838151+00:00
-- url     : https://prove2.me/theorems/a478b4e1-fd6c-573b-b2ac-afe8a9da2a56
-- title:
--   Composite mod3 3weight identity: Unconditional 3-Weight Deficit-1 Identity for all `n = 3m - 1` (`3 ∣ (n + 1)`, Theorem 4.1(a)):
-- statement:
--   Unconditional 3-Weight Deficit-1 Identity for all `n = 3m - 1` (`3 ∣ (n + 1)`, Theorem 4.1(a)):
--   For every `m ≥ 1`, `C(3m - 1, m - 1) + C(3m - 1, 2m) = C(3m - 1, m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.composite_mod3_3weight_identity` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1004-L1024

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.composite_mod3_3weight_identity (m : Nat) (hm : m ≥ 1) :
    binom (3 * m - 1) (m - 1) + binom (3 * m - 1) (2 * m) = binom (3 * m - 1) m := by sorry
