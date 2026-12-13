-- Prove2me | Theorems.hex_5e.hex_0a.Thm_Helfgott_typeI2_first_book
-- name    : Helfgott.typeI2_first_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T10:14:52.184498+00:00
-- url     : https://prove2.me/theorems/5e0a44b7-a3e8-58eb-852c-dbc21da062f1
-- title:
--   [H,(6.63)] Type I2 first-choice estimate (second Type I sum)
-- statement:
--   Type I$_2$ estimate of the first-choice Vaughan decomposition [H, §6.3]: under the same hypotheses,
--   $$\|S_{I,2}\|\le\frac{2.5106\,T^3}{\sqrt{\delta_0q}}+2.8\frac{2T^3}{\delta_0\varphi(q)}+(15.267\log(\delta_0q)+21.46)\frac{2T^3}{\delta_0q}+0.556\,T^2\sqrt T.$$
-- source:
--   calr3/ternary-goldbach, MinorArcs/FirstChoiceTypeI2c.lean, typeI2_first

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeI2_first_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeI2book α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      2.5106 * (T ^ 3 / √(delta0book δ * q)) + 2.8 * (2 * T ^ 3 / (delta0book δ * Nat.totient q)) +
        (15.267 * Real.log (delta0book δ * q) + 21.46) * (2 * T ^ 3 / (delta0book δ * q)) +
        0.556 * (T ^ 2 * √T) := by sorry

end Helfgott
