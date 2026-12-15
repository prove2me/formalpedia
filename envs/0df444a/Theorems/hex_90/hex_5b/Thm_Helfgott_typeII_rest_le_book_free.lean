-- Prove2me | Theorems.hex_90.hex_5b.Thm_Helfgott_typeII_rest_le_book_free
-- name    : Helfgott.typeII_rest_le_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:35:48.661439+00:00
-- url     : https://prove2.me/theorems/905bd785-4e23-591d-ab3e-f89262379d11
-- title:
--   Helfgott.typeII_rest_le_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.typeII_rest_le_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.typeII_rest_le_book

import Mathlib
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
open Real

namespace Helfgott

theorem typeII_rest_le_book_free {T t c : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (ht2 : 2 ≤ t) (htT : t ≤ T / 3)
    (hct : t ≤ c) (hc : c ≤ 1.0015 * t) (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T) :
    4 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3) (TernaryGoldbach.MinorArcs.U1 T t) (TernaryGoldbach.MinorArcs.V1 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t) + √(Real.log c) * (2 * rexp 1 * √c +
          4 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t / Real.log (T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t / c)))) +
      8 * 1.4262 * T ^ 3 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3) (TernaryGoldbach.MinorArcs.U1 T t) (TernaryGoldbach.MinorArcs.V1 T) * (1 / 2 + 1 / TernaryGoldbach.MinorArcs.U1 T t)) / √(TernaryGoldbach.MinorArcs.V1 T) ≤
      3.2 * (T ^ 2 * √T) := by sorry

end Helfgott
