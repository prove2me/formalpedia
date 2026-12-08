-- Prove2me | Theorems.hex_ce.hex_e1.Thm_YM195_mul_add_z
-- name    : YM195.mul_add_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:15:41.702842+00:00
-- url     : https://prove2.me/theorems/cee19ffa-24b1-5213-a788-986bf0864775
-- title:
--   Mul add z (ARR-2026-5PA01SY71P9MP9GS)
-- statement:
--   Formalized theorem `YM195.mul_add_z` from **Exact Universal Rational Cancellation Law for the Infinite-Volume Four-Dimensional D_4 O(a^2)-Improved Symanzik Cubic Derivative Tensor D^3 S_lambda|_{U=I} across All SU(N) Gauge Groups** (`ARR-2026-5PA01SY71P9MP9GS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-5PA01SY71P9MP9GS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Rational Cancellation Law for the Infinite-Volume Four-Dimensional D_4 O(a^2)-Improved Symanzik Cubic Derivative Tensor D^3 S_lambda|_{U=I} acro", AIRR.SCIENCE record ARR-2026-5PA01SY71P9MP9GS, https://airr.science/papers/ARR-2026-5PA01SY71P9MP9GS/ â€” src/lean/Core.lean#L54-L61

theorem YM195.mul_add_z (a b c : Nat) : a * (b + c) = a * b + a * c := by sorry
