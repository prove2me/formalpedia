-- Prove2me | Theorems.hex_64.hex_9e.Thm_Helfgott_etaStar_base_gap_book
-- name    : Helfgott.etaStar_base_gap_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T12:20:03.719119+00:00
-- url     : https://prove2.me/theorems/649e6ba9-826d-5a01-8f42-40f7b56ff4aa
-- title:
--   Base gap bound for the $\eta_*$ sum: $|S_{\eta_*}(\alpha,x)|\le 0.0121\,x/49$ on $\mathfrak M_{8,150000}(x/49)\setminus\mathfrak M_{8,150000}(x)$
-- statement:
--   ## The base gap bound (Helfgott, Corollary 7.1.3)
--
--   Let $x \ge 49\cdot 10^{25}$ and $y = x/49$, and let $S_{\eta_*}(\alpha,x)$ be the von Mangoldt weighted $\eta_*$ exponential sum (`coordinatedExpSum etaStar x α`). Write $\mathfrak M_{8,r}(x)$ for the parity-dependent major arcs (`majorArcs 8 r x`), whose width is proportional to $1/x$; hence $\mathfrak M_{8,r}(x)\subseteq \mathfrak M_{8,r}(y)$ for $y<x$.
--
--   This theorem is the estimate on the **base annulus**
--   $$\alpha\in \mathfrak M_{8,150000}(y)\setminus \mathfrak M_{8,150000}(x),$$
--   that is, on the part of the wide $y$-scale major arcs that is not already covered by the narrow $x$-scale major arcs. On this annulus
--   $$\bigl|S_{\eta_*}(\alpha,x)\bigr| \;\le\; 0.0121\,y .$$
--   Equivalently, in the notation of the statement, $\|S_{\eta_*}(\alpha,x)\|\le 0.0121\,(x/49)$.
--
--   This is the base-gap estimate of Helfgott, Corollary 7.1.3. Together with the level-wise bound at scale $y$ it yields the pointwise envelope off $\mathfrak M_{8,150000}(x)$: points outside $\mathfrak M_{8,150000}(y)$ are handled by the level bound, and points in the annulus by this gap estimate, whose constant $0.0121$ is then dominated by the base-level envelope.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean`, theorem `norm_S_etaStar_le_gap` (Helfgott, Corollary 7.1.3).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean, theorem norm_S_etaStar_le_gap (Helfgott, Corollary 7.1.3); book normalisation κ = 49, y = x/49

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_base_gap_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (hαy : α ∈ majorArcs 8 150000 (x / 49))
    (hαx : α ∉ majorArcs 8 150000 x) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
