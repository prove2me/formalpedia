-- Prove2me | Theorems.hex_d4.hex_59.Thm_Helfgott_norm_S_sub_coprime_le_book
-- name    : Helfgott.norm_S_sub_coprime_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T07:54:04.523735+00:00
-- url     : https://prove2.me/theorems/d4593310-2caf-54d6-9eda-0b760a48020f
-- title:
--   Coprime-part exponential-sum approximation (Helfgott Lemma 10.3.1, Step B)
-- statement:
--   Open leaf: for x at least 4.9e26 with 1<=q<=300000, the smoothed exponential sum S(etaPlus,x,alpha) differs from the coprime-part exponential sum expTsum(coprimePart q (cP x), alpha) by at most 1e-15*x.
-- source:
--   Helfgott, arXiv:1501.05438, Lemma 10.3.1; reference ArcChars.lean norm_S_sub_coprime_le

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_8d.hex_40.Def_Helfgott_EtaPlusL2_v4
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem norm_S_sub_coprime_le_book {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : q ≤ 300000) (α : ℝ) :
    ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α -
      TernaryGoldbach.expTsum (coprimePart q (cP x)) α‖ ≤ 1e-15 * x := by sorry

end Helfgott
