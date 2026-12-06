-- Prove2me | Theorems.hex_9c.hex_bc.Thm_DbarRegularity_sobolevNorm_const_smul
-- name    : DbarRegularity.sobolevNorm_const_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:40:41.728818+00:00
-- url     : https://prove2.me/theorems/9cbc962e-c008-5331-b8df-ac3cd1eecaa9
-- title:
--   Homogeneity of the W^{k,p} norm of C^k maps on an open set
-- statement:
--   Let $U\subseteq\mathbb{C}$ be open, $E$ a real normed space, $k\in\mathbb{N}$ and $p\in[0,\infty]$. For a map $f:\mathbb{C}\to E$ that is $C^k$ on $U$ and every $c\in\mathbb{R}$,
--   $$\|c f\|_{W^{k,p}(U)}=|c|\,\|f\|_{W^{k,p}(U)},$$
--   where $\|\varphi\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j\varphi\|_{L^p(U)}$ with $D^j\varphi$ the $j$-th Fréchet derivative measured in the operator norm.
--
--   Role: basic bookkeeping for rescaling arguments with Sobolev norms.
--
--   **Formalization Note** The norm is `DbarRegularity.sobolevNorm k p U` (values in `ℝ≥0∞`); smoothness is `ContDiffOn ℝ k`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- Homogeneity of the `W^{k,p}(U)` norm on an open set `U` for maps that are `C^k` on `U`:
`‖c • f‖_{W^{k,p}(U)} = |c| ‖f‖_{W^{k,p}(U)}` for every real `c`. -/
theorem sobolevNorm_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (c : ℝ) (f : ℂ → E) (hf : ContDiffOn ℝ k f U) :
    sobolevNorm k p U (c • f) = ‖c‖ₑ * sobolevNorm k p U f := by
  sorry

end DbarRegularity
