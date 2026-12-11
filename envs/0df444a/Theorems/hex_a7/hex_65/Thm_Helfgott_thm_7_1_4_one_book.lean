-- Prove2me | Theorems.hex_a7.hex_65.Thm_Helfgott_thm_7_1_4_one_book
-- name    : Helfgott.thm_7_1_4_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T08:30:34.316904+00:00
-- url     : https://prove2.me/theorems/a765483a-03e3-5ee8-bb14-65f84313b174
-- title:
--   Helfgott Theorem 7.1.4 (q = 1): principal-character smoothed-sum error bound
-- statement:
--   Open leaf. For the level-one (principal character) smoothed von Mangoldt exponential sum with etaPlus cutoff, at level x >= 4.9e26 and |delta| <= 6e5, the sum equals the Fourier transform of etaPlus at -delta times x up to error (1e-18 + 6.24e6/sqrt(x)) x.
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

/-- [H, Thm 7.1.4] q = 1: for x ≥ 4.9e26 and |δ| ≤ 6e5, the level-one smoothed sum satisfies
S(δ/x, x) = η̂₊(-δ) x + E x with |E| ≤ 1e-18 + 6.24e6/√x. -/
theorem thm_7_1_4_one_book {x : ℝ} (hx : 4.9e26 ≤ x) (χ : DirichletCharacter ℂ 1)
    {δ : ℝ} (hδ : |δ| ≤ 600000) :
    ‖Helfgott.ScharR χ (fun n => ((ArithmeticFunction.vonMangoldt n *
        TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) -
      𝓕 (fun u => (TernaryGoldbach.Helfgott.etaPlus u : ℂ)) (-δ) * x‖ ≤
      (1e-18 + 6.24e6 / √x) * x := by sorry

end Helfgott
