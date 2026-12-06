-- Prove2me | Theorems.hex_88.hex_c1.Thm_DbarRegularity_sobolevNorm_lt_top
-- name    : DbarRegularity.sobolevNorm_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:40:46.884269+00:00
-- url     : https://prove2.me/theorems/88c1b267-b7b6-589f-9e95-256256972d1c
-- title:
--   Maps that are C^k on a closed disk have finite W^{k,p} norm on the open disk
-- statement:
--   Let $E$ be a real normed space, $k\in\mathbb{N}$, $p\in[0,\infty]$, $c\in\mathbb{C}$ and $r>0$. If $f:\mathbb{C}\to E$ is $C^k$ on the closed disk $\bar B_r(c)$, then
--   $$\|f\|_{W^{k,p}(B_r(c))}<\infty,$$
--   where $\|\varphi\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j\varphi\|_{L^p(U)}$ with $D^j\varphi$ the $j$-th Fréchet derivative measured in the operator norm.
--
--   Role: lets Sobolev norms of maps smooth up to the boundary of a disk be manipulated as finite quantities.
--
--   **Formalization Note** The norm is `DbarRegularity.sobolevNorm k p U` (values in `ℝ≥0∞`); smoothness is `ContDiffOn ℝ k` on `closedBall c r`, and the norm is taken on `ball c r`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- A map that is `C^k` on a closed disk `closedBall c r` (`r > 0`) has finite `W^{k,p}` norm on the
open disk `ball c r`. -/
theorem sobolevNorm_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (c : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ k f (closedBall c r)) :
    sobolevNorm k p (ball c r) f < ⊤ := by
  sorry

end DbarRegularity
