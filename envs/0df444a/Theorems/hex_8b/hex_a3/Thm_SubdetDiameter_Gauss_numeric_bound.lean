-- Prove2me | Theorems.hex_8b.hex_a3.Thm_SubdetDiameter_Gauss_numeric_bound
-- name    : SubdetDiameter.Gauss.numeric_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:04.20947+00:00
-- url     : https://prove2.me/theorems/8ba37751-ff16-5b81-922a-eaeb5906ba35
-- title:
--   Numerical inequality closing the breadth-first-search count
-- statement:
--   For integers $n\ge1$ and $\Delta\ge1$ put $\alpha=\sqrt{2/\pi}/(\Delta^2n^{5/2})$ and
--
--   $$K=\sqrt{2\pi}\,\Delta^2n^{5/2}\ln\big(2^n\,n!\,n^{n/2}\Delta^n\big).$$
--
--   Then
--
--   $$(1+\alpha)^{\lfloor K\rfloor+1}\cdot\frac{1}{(2\pi e)^{n/2}(n\Delta)^n}\ >\ \frac12.$$
--
--   This is the calculation at the end of the proof of Theorem 2 of the source (Eq. (1) and the bound on $\mathrm{vol}(I_0)$): after $\lfloor K\rfloor+1$ breadth-first-search rounds the discovered normal cones have Gaussian measure more than one half. It uses $\ln(1+\alpha)\ge\alpha\ln 2$ for $0\le\alpha\le1$.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 3-4, proof of Theorem 2, Eq. (1)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem numeric_bound (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    1 / 2 < (1 + Real.sqrt (2 / Real.pi) / ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2))) ^
        (⌊Real.sqrt (2 * Real.pi) * (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) *
          Real.log (2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) * (Δ : ℝ) ^ n)⌋₊ + 1) *
      (1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n)) := by sorry

end SubdetDiameter.Gauss
