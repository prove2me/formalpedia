-- Prove2me | Theorems.hex_54.hex_53.Thm_Helfgott_gxbook_antitoneOn_book
-- name    : Helfgott.gxbook_antitoneOn_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T01:28:02.652022+00:00
-- url     : https://prove2.me/theorems/54530df8-5ec8-53fd-ac33-cefd8ccc3fae
-- title:
--   $g_x(r)$ is non-increasing on $[670,\,x^{1/3}/6]$
-- statement:
--   ## Monotonicity of the level function $g_x$
--
--   For $x\ge2.16\cdot10^{20}$, the function
--   $$g_x(r)=\frac{(R_{x,2r}\log 2r+0.8764)\sqrt{\digamma(r)}+2.511}{\sqrt{2r}}+\frac{L_{2r}}{r}+3.8\,x^{-1/6}$$
--   is non-increasing on $r\in[670,\,x^{1/3}/6]$.
--
--   **Proof mechanism.** On this range each ingredient is monotone: $\digamma(r)=e^{\gamma}\log\log r+2.50637/\log\log r$ is increasing (its derivative has sign $e^{\gamma}-2.50637/((\log\log r)^2)\ge0$), hence $L_{2r}$ is increasing; $R_{x,2r}$ and $\log 2r$ increase with $r$ while $\sqrt{2r}$ and $r$ in the denominators grow, and the derivatives of $R_{x,2r}\log 2r$ etc. satisfy the required sign. The book constant $e^{0.5772\ldots}\ge1.5$ is what makes $\digamma'>0$. This is `gx_antitoneOn` with the book normalisation of $\digamma$.
--
--   **Role.** Lets one replace the true parameter $r_\alpha$ by the smaller level $\min(1,w)n$ in the first case of Theorem 3.1.1, since $r_\alpha\ge\min(1,w)n$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/GMono.lean` theorem `gx_antitoneOn` (book constants).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/GMono.lean gx_antitoneOn

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem gxbook_antitoneOn_book (z : ℝ) (hz : 2.16e20 ≤ z) :
    AntitoneOn (fun r => gxbook z r) (Set.Icc 670 (z ^ (1 / 3 : ℝ) / 6)) := by sorry

end Helfgott
