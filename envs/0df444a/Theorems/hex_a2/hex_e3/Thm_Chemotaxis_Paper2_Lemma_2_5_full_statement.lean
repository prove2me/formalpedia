-- Prove2me | Theorems.hex_a2.hex_e3.Thm_Chemotaxis_Paper2_Lemma_2_5_full_statement
-- name    : Chemotaxis.Paper2.Lemma_2_5_full_statement
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:51.770006+00:00
-- url     : https://prove2.me/theorems/a2e3a921-0751-5a51-bf76-2bd3c2d5d228
-- title:
--   Sharp scalar bound and dependence on the exponent parameter
-- statement:
--   Let $\beta>0$ be a real parameter and let $v>0$ be a real variable. Define $M(\beta)=\left(\frac{\beta}{1+\beta}\right)^{1+\beta}$.
--
--   1. For every $\beta>0$ and every $v>0$,
--   $$
--   \frac{\beta v}{(1+v)^{1+\beta}}\le M(\beta).
--   $$
--   2. For every $\beta>0$, equality is attained at $v=1/\beta$.
--   3. The function $M$ is strictly increasing on $(0,\infty)$, meaning that $M(\beta_1)<M(\beta_2)$ for all real parameters $0<\beta_1<\beta_2$.
--   4. As $\beta$ approaches zero through positive values, $M(\beta)$ tends to zero.
--   5. As $\beta$ tends to positive infinity, $M(\beta)$ tends to $\exp(-1)$, the value of the real exponential function at $-1$.
--
--   For each fixed positive parameter $\beta$, the result identifies $M(\beta)$ as the least upper bound of the displayed scalar expression over all $v>0$. It also specifies how this sharp bound varies with $\beta$ and gives its limits at both ends of the positive parameter interval.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 2.5, PDF p. 20.
-- source:
--   Chemotaxis/Paper2/GlobalExistenceCriteria.lean, lines 903-919, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis

theorem Chemotaxis.Paper2.Lemma_2_5_full_statement :
    (∀ beta v : ℝ, 0 < beta → 0 < v →
      beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta) ∧
    (∀ beta : ℝ, 0 < beta →
      beta * (1 / beta) / (1 + 1 / beta) ^ (1 + beta) =
        Psi_beta beta) ∧
    StrictMonoOn Psi_beta (Set.Ioi (0 : ℝ)) ∧
    Tendsto Psi_beta (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto Psi_beta atTop (𝓝 (Real.exp (-1))) := by sorry
