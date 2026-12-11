-- Prove2me | Theorems.hex_bc.hex_9f.Thm_Helfgott_thm_7_1_4_even_book
-- name    : Helfgott.thm_7_1_4_even_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T08:30:31.600491+00:00
-- url     : https://prove2.me/theorems/bc9f219b-e56f-5e51-8057-63ffb292eac4
-- title:
--   Helfgott Theorem 7.1.4 (even q): smoothed character-sum error bound under Platt GRH
-- statement:
--   Open leaf. For a primitive character of even conductor q <= 300000, Platt verification at height max(1e8/q, 200 + 7.5e7/q): at level x >= 4.9e26 and |delta| <= 1.2e6/q, the smoothed character sum equals the principal-character main term (when q = 1) up to error (7.5e-8 + 7.7e6/sqrt(x))/sqrt(q) times x.
-- source:
--   Helfgott, arXiv:1501.05438, Theorem 7.1.4; reference Thm714.lean (Platt verification chain)

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
import Definitions.hex_56.hex_72.Def_Helfgott_GRHPlatt
import Definitions.hex_1f.hex_34.Def_Helfgott_ScharReal
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- [H, Thm 7.1.4] evenq ≤ 300000 (Platt verification at max(1e8/q, 200 + 7.5e7/q)), with
|E| ≤ (7.5e-8 + 7.7e6/√x)/√q for |δ| ≤ 1.2e6/q. -/
theorem thm_7_1_4_even_book {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} [NeZero q] (heven : Even q)
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 1200000 / q) :
    ‖Helfgott.ScharR χ (fun n => ((ArithmeticFunction.vonMangoldt n *
        TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) -
      (if q = 1 then 𝓕 (fun u => (TernaryGoldbach.Helfgott.etaPlus u : ℂ)) (-δ) * x else 0)‖ ≤
      ((7.5e-8 + 7.7e6 / √x) / √q) * x := by sorry

end Helfgott
