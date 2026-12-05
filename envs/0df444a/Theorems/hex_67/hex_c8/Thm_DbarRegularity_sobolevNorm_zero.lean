-- Prove2me | Theorems.hex_67.hex_c8.Thm_DbarRegularity_sobolevNorm_zero
-- name    : DbarRegularity.sobolevNorm_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:51:25.013473+00:00
-- url     : https://prove2.me/theorems/67c87eb3-387a-58a1-9d32-02fc0bedf727
-- title:
--   The W^{k,p} norm of the zero map vanishes
-- statement:
--   For every real normed space $E$, $k\in\mathbb{N}$, $p\in[0,\infty]$ and $U\subseteq\mathbb{C}$, the zero map $0:\mathbb{C}\to E$ has $\|0\|_{W^{k,p}(U)}=\sum_{j=0}^{k}\|D^j0\|_{L^p(U)}=0$.
--
--   Role: base case for iterative constructions measured in Sobolev norms that start at the zero map.
--
--   **Formalization Note** The norm is `DbarRegularity.sobolevNorm k p U` (values in `ℝ≥0∞`), applied to `fun _ => 0`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Section 3.1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The `W^{k,p}(U)` norm of the zero map vanishes. -/
theorem sobolevNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 := by
  sorry

end DbarRegularity
