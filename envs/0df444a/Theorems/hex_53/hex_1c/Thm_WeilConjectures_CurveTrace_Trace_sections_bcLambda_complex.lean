-- Prove2me | Theorems.hex_53.hex_1c.Thm_WeilConjectures_CurveTrace_Trace_sections_bcLambda_complex
-- name    : WeilConjectures.CurveTrace.Trace.sections_bcLambda_complex
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T02:57:03.286477+00:00
-- url     : https://prove2.me/theorems/531ce2a5-45fc-55ad-b689-5de0b0788db4
-- title:
--   Global sections of the finite base change map, read degreewise on a complex
-- statement:
--   Let $g:Y'\to Y$ be a finite morphism, $\sigma:Y\to Y$ and $\sigma':Y'\to Y'$ automorphisms with $g\circ\sigma'=\sigma\circ g$, $K$ a bounded below complex of sheaves of $\mathbb Z/n$-modules on $Y'_{\text{ét}}$ and $\varphi:\sigma'^*K\to K$. In each degree $q$, under $\Gamma(Y,g_*-)\cong\Gamma(Y',-)$, the global sections of the identification $\sigma^*\cong$ (on $g_*K^q$), followed by the base change map $\sigma^*g_*\to g_*\sigma'^*$ at $K^q$ and by $g_*(\varphi^q)$, equal the global sections of the identification $\sigma'^*\cong$ (on $K^q$) followed by $\varphi^q$.
--
--   **Formalization Note.** This is `sections_bcLambda` read on the terms of a complex, in the form produced by `closedTheta_sections_abs`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

theorem WeilConjectures.CurveTrace.Trace.sections_bcLambda_complex (K : CochainComplex.Plus (Sheaves Y' n))
    (φ : (coefficientPullback n σ').mapCochainComplexPlus.obj K ⟶ K) (q : ℤ) :
    (nativeSectionsPullbackIso n σ).hom.app
        (((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K).obj.X q) ≫
      (nativeSections Y n).map (𝟙 (((coefficientPullback n σ).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K)).obj.X q)) ≫
      (nativeSections Y n).map ((bcΛ n g σ σ' hσ).app (K.obj.X q)) ≫
      (nativeSections Y n).map
        (((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.map φ).hom.f q) ≫
      (pushSectionsIso n g).hom.app (K.obj.X q) =
    (pushSectionsIso n g).hom.app (K.obj.X q) ≫
      (nativeSectionsPullbackIso n σ').hom.app (K.obj.X q) ≫
      (nativeSections Y' n).map (𝟙 (((coefficientPullback n σ').mapCochainComplexPlus.obj K).obj.X q)) ≫
      (nativeSections Y' n).map (φ.hom.f q) := by sorry
