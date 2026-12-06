-- Prove2me | Theorems.hex_5c.hex_c7.Thm_DbarRegularity_eqOn_zero_of_sobolevNorm_eq_zero
-- name    : DbarRegularity.eqOn_zero_of_sobolevNorm_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:40:48.775572+00:00
-- url     : https://prove2.me/theorems/5cc7ffb2-0f83-5541-9819-41fa99a04cd2
-- title:
--   A continuous map with vanishing W^{k,p} norm on an open set is zero there
-- statement:
--   Let $U\subseteq\mathbb{C}$ be open, $E$ a real normed space, $k\in\mathbb{N}$ and $0<p\le\infty$. If $f:\mathbb{C}\to E$ is continuous on $U$ and $\|f\|_{W^{k,p}(U)}=0$, then $f=0$ on $U$, where $\|\varphi\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j\varphi\|_{L^p(U)}$ with $D^j\varphi$ the $j$-th Fréchet derivative measured in the operator norm.
--
--   Role: definiteness of the Sobolev norm on continuous maps, used in normalization arguments.
--
--   **Formalization Note** The norm is `DbarRegularity.sobolevNorm k p U` (values in `ℝ≥0∞`); continuity is `ContinuousOn f U`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- A map continuous on an open set `U` whose `W^{k,p}(U)` norm vanishes (`p ≠ 0`) is zero on `U`. -/
theorem eqOn_zero_of_sobolevNorm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) (U : Set ℂ) (hU : IsOpen U) (f : ℂ → E)
    (hf : ContinuousOn f U) (h0 : sobolevNorm k p U f = 0) :
    Set.EqOn f 0 U := by
  sorry

end DbarRegularity
