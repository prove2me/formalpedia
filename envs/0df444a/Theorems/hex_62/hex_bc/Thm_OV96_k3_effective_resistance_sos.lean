-- Prove2me | Theorems.hex_62.hex_bc.Thm_OV96_k3_effective_resistance_sos
-- name    : OV96.k3_effective_resistance_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:14:04.933304+00:00
-- url     : https://prove2.me/theorems/62bc3bc7-fd6f-5b77-8791-7921ed248217
-- title:
--   K3 effective resistance sos: Exact K_3 effective-resistance SOS identity:
-- statement:
--   Exact K_3 effective-resistance SOS identity:
--       3(a^2(b+c) + b^2(c+a) + c^2(a+b)) - 2(a+b+c)(ab+bc+ca) = c(a-b)^2 + a(b-c)^2 + b(c-a)^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.k3_effective_resistance_sos` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L426-L505

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.k3_effective_resistance_sos (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a) =
      c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a))) ∧
    (0 ≤ 3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a)) := by sorry
