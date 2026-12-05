-- Prove2me | Theorems.hex_da.hex_f5.Thm_DbarRegularity_sobolevNorm_add_le
-- name    : DbarRegularity.sobolevNorm_add_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:31:14.769162+00:00
-- url     : https://prove2.me/theorems/daf58267-d8a0-512d-92ce-673013c40ded
-- title:
--   Triangle inequality for the W^{k,p} norm of C^k maps on an open set
-- statement:
--   Let $U\subseteq\mathbb{C}$ be open, $E$ a real normed space, $k\in\mathbb{N}$ and $1\le p\le\infty$. For maps $f,g:\mathbb{C}\to E$ that are $C^k$ on $U$,
--   $$\|f+g\|_{W^{k,p}(U)}\le\|f\|_{W^{k,p}(U)}+\|g\|_{W^{k,p}(U)},$$
--   where $\|\varphi\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j\varphi\|_{L^p(U)}$ with $D^j\varphi$ the $j$-th Fréchet derivative measured in the operator norm.
--
--   Role: basic bookkeeping for iterative constructions that add up corrections measured in Sobolev norms.
--
--   **Formalization Note** The norm is `DbarRegularity.sobolevNorm k p U` (values in `ℝ≥0∞`); smoothness is `ContDiffOn ℝ k` on `U`.
-- source:
--   Standard (Minkowski's inequality applied to each derivative order); cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The triangle inequality for the `W^{k,p}(U)` norm on an open set `U`, for `p ≥ 1` and maps that are
`C^k` on `U`: `‖f + g‖_{W^{k,p}(U)} ≤ ‖f‖_{W^{k,p}(U)} + ‖g‖_{W^{k,p}(U)}`. -/
theorem sobolevNorm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    sobolevNorm k p U (f + g) ≤ sobolevNorm k p U f + sobolevNorm k p U g := by
  sorry

end DbarRegularity
