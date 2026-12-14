-- Prove2me | Theorems.hex_98.hex_8f.Thm_TernaryGoldbach_MinorArcs_theorem_3_1_1_first_gamma_v2
-- name    : TernaryGoldbach.MinorArcs.theorem_3_1_1_first_gamma_v2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T12:09:17.149604+00:00
-- url     : https://prove2.me/theorems/988f81a3-02b8-524e-bfc1-b254b0b4d92b
-- title:
--   Theorem 3.1.1 first case (gamma-free, non-book, direct PrelimAxioms5)
-- statement:
--   ## Theorem 3.1.1 first case (gamma-free, non-book)
--
--   With $T=x^{1/3}$, $t=\delta_0q$:
--   $$|S_{\eta_2}(\alpha,x)|\le\frac{(0.27125\,C_{x,t}+0.41415)\log t+0.8764}{\sqrt{\delta_0\varphi(q)}}\,x+\frac{2.511x}{\sqrt t}+\frac{2x}{t}\Big(\frac{q}{\varphi(q)}(\tfrac{13}4\log t+7.82)+13.66\log t+37.55\Big)+3.8x^{5/6}.$$
--
--   Uses the gamma-free non-book first-choice Vaughan decomposition. This is exactly `theorem_3_1_1_first` from the repository (FirstChoiceFinal.lean) with no dependency on the truncated gamma package.
-- source:
--   https://github.com/calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/FirstChoiceFinal.lean (theorem_3_1_1_first)

import Mathlib
import Definitions.hex_89.hex_e6.Def_TG311_pub
import Definitions.hex_13.hex_9f.Def_PrelimAxioms5
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2 S)

set_option maxHeartbeats 4000000 in
theorem theorem_3_1_1_first_gamma_v2 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖S eta2 (T ^ 3) α‖ ≤
      ((0.27125 * Cxt T (delta0 δ * q) + 0.41415) * Real.log (delta0 δ * q) + 0.8764) /
          √(delta0 δ * Nat.totient q) * T ^ 3 +
        2.511 * T ^ 3 / √(delta0 δ * q) +
        2 * T ^ 3 / (delta0 δ * q) * ((q : ℝ) / Nat.totient q *
          (13 / 4 * Real.log (delta0 δ * q) + 7.82) + 13.66 * Real.log (delta0 δ * q) + 37.55) +
        3.8 * (T ^ 2 * √T) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  exact theorem_3_1_1_first hT h hqT

end TernaryGoldbach.MinorArcs
