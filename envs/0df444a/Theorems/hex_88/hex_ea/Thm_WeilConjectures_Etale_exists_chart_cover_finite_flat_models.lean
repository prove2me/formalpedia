-- Prove2me | Theorems.hex_88.hex_ea.Thm_WeilConjectures_Etale_exists_chart_cover_finite_flat_models
-- name    : WeilConjectures.Etale.exists_chart_cover_finite_flat_models
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:19.223829+00:00
-- url     : https://prove2.me/theorems/88eade48-8a01-5173-b2e6-ced76c79794b
-- title:
--   A cover by charts with finite flat locally projective models
-- statement:
--   Let $K$ be algebraically closed, $g:X\to\operatorname{Spec}K$ proper and $f:X\to X$ finite flat of finite presentation. There are affine opens $\iota_i:W_i\to X$ with chart data, their preimages $\iota'_i:W'_i\to X$ covering $X$ with $b_i=f|_{W'_i}$ finite flat (cartesian squares), and for each $i$ a finite locally projective model of $b_i$ composed with the chart map.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Global (Var 3) for the generator traces”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.11, p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.exists_chart_cover_finite_flat_models (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (_ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (_ : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (_ : f ≫ g = g) :
    ∃ (I : Type) (W W' : I → Scheme.{0}) (ι : ∀ i, W i ⟶ X) (ι' : ∀ i, W' i ⟶ X)
      (_ : ∀ i, IsOpenImmersion (ι i)) (_ : ∀ i, IsOpenImmersion (ι' i))
      (D : ∀ i, ChartDatum K d (𝟙 X) g (ι i)) (b : ∀ i, W' i ⟶ W i)
      (_ : ∀ i, IsFinite (b i)) (_ : ∀ i, Flat (b i)) (_ : ∀ i, LocallyOfFinitePresentation (b i))
      (_ : ∀ i, TopologicalSpace.NoetherianSpace (W' i)),
      (∀ i, IsPullback (ι' i) (b i) f (ι i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (ι' i).base) ∧
        ∀ i, ∃ a' : Model (b i ≫ (D i).u), IsFinite a'.p ∧ LocallyProjective K a'.p := by sorry
