-- Prove2me | Theorems.hex_65.hex_5b.Thm_Helfgott_typeII_first_book_free
-- name    : Helfgott.typeII_first_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T00:48:50.698001+00:00
-- url     : https://prove2.me/theorems/655bd517-ddaf-51a6-a0f2-a0b620aa48f2
-- title:
--   [H,(6.63)] Type II first-choice estimate (gamma-free numerics clone)
-- statement:
--   Type II estimate of the first-choice Vaughan decomposition [H, §6.4]: under the same hypotheses,
--   $$\|S_{II}\|\le\frac{T^3}{\sqrt{\delta_0\varphi(q)}}\sqrt{C_{T,\delta_0q}(\log(\delta_0q)+0.002)+\tfrac12\log(4\delta_0q)}\sqrt{0.30214\log(\delta_0q)+0.7468}+3.2\,T^2\sqrt T.$$
--
--   Gamma-compatible clone: identical statement using the gamma-free TypeIDefs2_free module.
-- source:
--   Clone of proved platform node Helfgott.typeII_first_book with the redundant non-gamma numerics import removed.

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeII_first_book_free {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeIIbook α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      T ^ 3 / √(delta0book δ * Nat.totient q) *
          (√(Cxtbook T (delta0book δ * q) * (Real.log (delta0book δ * q) + 0.002) +
              Real.log (4 * (delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by sorry

end Helfgott
