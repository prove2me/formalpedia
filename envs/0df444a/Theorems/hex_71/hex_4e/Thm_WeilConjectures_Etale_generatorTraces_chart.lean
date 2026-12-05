-- Prove2me | Theorems.hex_71.hex_4e.Thm_WeilConjectures_Etale_generatorTraces_chart
-- name    : WeilConjectures.Etale.generatorTraces_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T08:11:38.956987+00:00
-- url     : https://prove2.me/theorems/714e20c3-1a99-5cf2-8787-a559b032e7de
-- title:
--   The generator traces satisfy the chart characterization
-- statement:
--   For a proper locally projective model $(j,p)$ of relative dimension $d$ over an algebraically closed field, the generator traces of the open sets of $U$ agree, on every chart datum of an open immersion $\iota:W\to U$, with the chart base trace.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9, pp. 359–360. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.generatorTraces_chart (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι]
    (D : ChartDatum K d j p ι) (ν : ℕ) :
    (generatorTraces ℓ hℓ j p hp d).tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν := by sorry
