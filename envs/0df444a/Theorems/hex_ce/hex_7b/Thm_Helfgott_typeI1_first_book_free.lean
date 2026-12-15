-- Prove2me | Theorems.hex_ce.hex_7b.Thm_Helfgott_typeI1_first_book_free
-- name    : Helfgott.typeI1_first_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T00:48:37.451915+00:00
-- url     : https://prove2.me/theorems/ce7b1923-4f79-5f96-8ebb-64da26a600cd
-- title:
--   [H,(6.63)] Type I first-choice estimate (logarithmic Type I sum) (gamma-free numerics clone)
-- statement:
--   Type I estimate of the first-choice Vaughan decomposition [H, §6.3]: for $T\ge 6\cdot10^6$, $2\alpha\equiv a/q+\delta/T^3\pmod1$ with $(a,q)=1$, $q\le\tfrac34T^2$, $|\delta|/T^3\le 1/(q\tfrac34T^2)$ and $q\le T/6$,
--   $$\|S_{I,1}\|\le 3.8\frac{2T^3}{\delta_0\varphi(q)}+(\log(\delta_0q)+2.96)\frac{2T^3}{\delta_0q}+0.014\,T^2\sqrt T.$$
--
--   Gamma-compatible clone: identical statement using the gamma-free TypeIDefs2_free module.
-- source:
--   Clone of proved platform node Helfgott.typeI1_first_book with the redundant non-gamma numerics import removed.

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeI1_first_book_free {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeILog α (T ^ 3) (U1book T (delta0book δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (delta0book δ * Nat.totient q)) +
        (Real.log (delta0book δ * q) + 2.96) * (2 * T ^ 3 / (delta0book δ * q)) + 0.014 * (T ^ 2 * √T) := by sorry

end Helfgott
