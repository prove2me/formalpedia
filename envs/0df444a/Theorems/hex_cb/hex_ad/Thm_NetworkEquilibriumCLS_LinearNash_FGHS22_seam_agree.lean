-- Prove2me | Theorems.hex_cb.hex_ad.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_seam_agree
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.seam_agree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:17.326803+00:00
-- url     : https://prove2.me/theorems/cbad71f4-e943-5eb8-9c96-21ccc103b481
-- title:
--   Edge classes of neighbouring FGHS22 big squares agree
-- statement:
--   Let $I$ be a valid abstract instance of the FGHS22 construction with $V$ vertices, successor map $S$ and predecessor map $P$. Let $T(x,y)$ be the type of the big square in column $x$ and row $y$ (`AbsInst.bigType`). Then neighbouring big squares have matching edge classes:
--
--   1. for $1 \le x$, $x+1 \le V$ and $1 \le y \le V$,
--   $$\mathrm{Rcls}\big(T(x,y)\big) = \mathrm{Lcls}\big(T(x+1,y)\big);$$
--   2. for $1 \le x$ and $1 \le y$,
--   $$\mathrm{Tcls}\big(T(x,y)\big) = \mathrm{Bcls}\big(T(x,y+1)\big).$$
--
--   This is the combinatorial core of the seam case in FGHS22 Lemma 4.3. The line segments drawn for the edges $v \to S(v)$ of the End-of-Line graph continue across every boundary between two big squares, because the successor and predecessor maps are mutually consistent: $S(v) = w \ne v$ implies $P(w) = v$, and conversely.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (construction, Figures 5–9) and Section 4.3, proof of Lemma 4.3 (p. 42)

import Mathlib
import Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem seam_agree (I : AbsInst) (hI : I.Valid) :
    (∀ x y : ℕ, 1 ≤ x → x + 1 ≤ I.V → 1 ≤ y → y ≤ I.V →
      Seam.Rcls (I.bigType x y) = Seam.Lcls (I.bigType (x + 1) y)) ∧
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Seam.Tcls (I.bigType x y) = Seam.Bcls (I.bigType x (y + 1))) := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
