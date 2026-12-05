-- Prove2me | Theorems.hex_b6.hex_2b.Thm_WeilConjectures_Etale_eq_of_eq_on_chart_contributions
-- name    : WeilConjectures.Etale.eq_of_eq_on_chart_contributions
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:17.101144+00:00
-- url     : https://prove2.me/theorems/b62b2423-f705-5636-a911-54187013423c
-- title:
--   Joint epimorphy of the chart contributions to $H^{2d}$
-- statement:
--   Let $X$ be proper over an algebraically closed $K$ with an open cover $\iota'_i$. Two maps out of $H^{2d}(X,\Lambda_\nu)$ that agree after each contribution $H^{2d}_c(W'_i,\Lambda_\nu)\to H^{2d}(X,\Lambda_\nu)$ are equal (Čech joint epimorphy).
-- source:
--   Auxiliary step, of this formalization, in the proof of “Global (Var 3) for the generator traces”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.11, p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.eq_of_eq_on_chart_contributions (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (ν : ℕ) {I : Type} {W' : I → Scheme.{0}} (ι' : ∀ i, W' i ⟶ X) [∀ i, IsOpenImmersion (ι' i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι' i).base) {M : Ab.{1}}
    (α β : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ M)
    (h : ∀ i, (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) (ι' i) (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ α =
      (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) (ι' i) (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ β) :
    α = β := by sorry
