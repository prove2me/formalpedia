-- Prove2me | Theorems.hex_a4.hex_a0.Thm_OV96_allGeOne_eraseAt
-- name    : OV96.allGeOne_eraseAt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:12:21.935436+00:00
-- url     : https://prove2.me/theorems/a4a08ffb-785d-5e8f-840f-f348a80c1061
-- title:
--   All Ge One erase At (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.allGeOne_eraseAt` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L54-L61

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.allGeOne_eraseAt (k : Nat) (xs : List Int) (h : allGeOne xs) :
    allGeOne (eraseAt k xs) := by sorry
