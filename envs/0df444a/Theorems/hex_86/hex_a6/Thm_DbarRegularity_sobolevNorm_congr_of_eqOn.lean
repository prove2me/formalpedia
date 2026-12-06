-- Prove2me | Theorems.hex_86.hex_a6.Thm_DbarRegularity_sobolevNorm_congr_of_eqOn
-- name    : DbarRegularity.sobolevNorm_congr_of_eqOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:31:08.278228+00:00
-- url     : https://prove2.me/theorems/86a60754-cc19-57e0-bf2f-9ffcc7f436e8
-- title:
--   The W^{k,p} norm on an open set depends only on the values there
-- statement:
--   Let $E$ be a real normed space, $k\in\mathbb{N}$, $p\in[0,\infty]$ and let $U\subseteq\mathbb{C}$ be open. If $f,g:\mathbb{C}\to E$ agree on $U$, then
--   $$\|f\|_{W^{k,p}(U)}=\|g\|_{W^{k,p}(U)},$$
--   where $\|\varphi\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j\varphi\|_{L^p(U)}$ is computed with the Fréchet derivatives of $\varphi$.
--
--   Role: lets estimates for the $W^{k,p}(U)$ norm be transferred between maps that differ only outside the open set $U$ (for instance between a smooth extension and a locally defined expression).
--
--   **Formalization Note**: the norm is `DbarRegularity.sobolevNorm k p U`, the sum over `j ≤ k` of `eLpNorm (iteratedFDeriv ℝ j φ) p (volume.restrict U)`, valued in `ℝ≥0∞`; agreement on `U` is `Set.EqOn f g U`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- On an open set `U`, the `W^{k,p}(U)` norm only depends on the values on `U`: maps that agree on `U`
have the same `W^{k,p}(U)` norm. -/
theorem sobolevNorm_congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g := by
  sorry

end DbarRegularity
