-- Prove2me | Theorems.hex_95.hex_9d.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T17:52:39.835341+00:00
-- url     : https://prove2.me/theorems/959d0bc4-7270-53c9-9cb1-98b3d35abf19
-- title:
--   N2''' child B3'-COV: the mechanical change of variables u = e^{-t} for the Bernstein representation (fractional integrability peeled as hypothesis)
-- statement:
--   Child B3'-COV of the Bernstein extension build (the peeled, mechanical half of B3' changeOfVariables, 1a2fc50a): for a measure $\gamma$ supported on $[0,1]$ and $x > 0$, with the fractional integrability of $u^{x-1}$ against $\gamma$ on $(0,1]$ taken as a hypothesis (that integrability, and the extension of the moment identity to real $x$, are the content of the sibling leaf B3-KEY, not of this leaf), the explicit pushforward $\sigma_0 = (-\log)_*\big(u^{-1} \cdot \gamma|_{(0,\infty)}\big)$ satisfies $\sigma_0((-\infty,0)) = 0$ and the change-of-variables identity $\int_{[0,\infty)} e^{-xt}\,\sigma_0(dt) = \int_{(0,1]} u^{x-1}\,\gamma(du)$. The atom of $\gamma$ at $1$ becomes the atom of $\sigma_0$ at $0$ (allowed); the atom at $0$ is cut by the restriction to $(0,\infty)$. The proof is `integral_map` for the measurable embedding $-\log$ composed with the with-density and restriction lemmas. Note on the statement's density: the decomposition's transcription $(\uparrow(u^{-1}) : \mathbb{R}_{\ge 0}\cup\{\infty\})$ does not elaborate in Lean (Mathlib has no coercion $\mathbb{R} \to \mathbb{R}_{\ge 0}\cup\{\infty\}$), so the density is written $\mathrm{ENNReal.ofReal}\,(u^{-1})$, which is the same value at every $u > 0$, the only points the restricted measure charges.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build, decomposition of B3' (changeOfVariables, 1a2fc50a) into COV + KEY, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov :
  ∀ (γ : Measure ℝ) (x : ℝ),
    γ (Set.Icc 0 1)ᶜ = 0 → 0 < x →
    IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ →
    (Measure.map (fun u => -Real.log u)
      ((γ.restrict (Set.Ioi 0)).withDensity (fun u => ENNReal.ofReal (u⁻¹)))) (Set.Iio 0) = 0 ∧
    ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂(Measure.map (fun u => -Real.log u)
      ((γ.restrict (Set.Ioi 0)).withDensity (fun u => ENNReal.ofReal (u⁻¹)))) =
      ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  sorry

end Kyprianou.Ch09
