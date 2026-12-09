-- Prove2me | Theorems.hex_86.hex_16.Thm_Helfgott_etaTwo_second_case_bridge_ratio_book
-- name    : Helfgott.etaTwo_second_case_bridge_ratio_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:18:13.403866+00:00
-- url     : https://prove2.me/theorems/86165e53-896e-5484-ae69-dfd0fdf43777
-- title:
--   [H, Lemma C.2.2] $q/\varphi(q)\le1.948\log\log T+1$ for $q\le T/6$
-- statement:
--   ## [H, Lemma C.2.2]: $q/\varphi(q)\le1.948\log\log T+1$ for $q\le T/6$
--
--   Let $z\ge2.16\cdot10^{20}$, $T=z^{1/3}$ and $q\le T/6$ (so $T\ge6\cdot10^6$). Then
--   $$\frac{q}{\varphi(q)}\ \le\ 1.948\,\log\log T+1 .$$
--
--   **Proof content.** [H, Lemma C.2.2] (= [RS62, Thm 15]) `div_totient_lt` gives $q/\varphi(q)\le e^{\gamma}\log\log(T/6)+2.50637/\log\log(T/6)$; with $\log\log(T/6)\ge2.50637$ and $\log\log$ monotone this is $≤ 1.948\log\log T+1$ (using $e^{\gamma}\le1.948$). All the analytic content is in the explicit Mertens-product machine `Prelim/MertensProduct.lean` (`bigF_gt`, `div_totient_lt`), which rests on `[Fact PlattGRH]` (Lemke-Oliver/Platt verification of RH up to $10^{10}$).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondBridge.lean` (`div_totient_le_loglog`) and `Prelim/MertensProduct.lean`.
-- source:
--   calr3/ternary-goldbach MinorArcs/SecondBridge.lean div_totient_le_loglog + Prelim/MertensProduct.lean div_totient_lt

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_bridge_ratio_book (z : ℝ) (q : ℕ)
    (hz : 2.16e20 ≤ z) (hq1 : 1 ≤ q) (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log (Real.log (z ^ (1 / 3 : ℝ))) + 1 := by sorry

end Helfgott
