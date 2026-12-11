-- Prove2me | Theorems.hex_6d.hex_35.Thm_OV96_int_pow_nonneg
-- name    : OV96.int_pow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:11:59.364761+00:00
-- url     : https://prove2.me/theorems/6d35d22b-2bed-527e-aaa6-70011c00e1fa
-- title:
--   Int pow nonneg (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.int_pow_nonneg` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L21-L24

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.int_pow_nonneg (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by sorry
