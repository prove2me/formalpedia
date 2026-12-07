-- Prove2me | Theorems.hex_b4.hex_20.Thm_WeilConjectures_CurveTrace_Trace_sections_bcLambda
-- name    : WeilConjectures.CurveTrace.Trace.sections_bcLambda
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:37:44.415589+00:00
-- url     : https://prove2.me/theorems/b420daa4-064e-594c-81c2-feacbc3acaa2
-- title:
--   Global sections of the base change map for a finite pushforward
-- statement:
--   Let $g:Y'\to Y$ be finite and $\sigma$, $\sigma'$ automorphisms with $\sigma'\circ g=g\circ\sigma$ (universe $0$). For $\mathbb Z/n$-module sheaves $M$, $H$ on $Y'$ and $v:\sigma'^{*}M\to H$, on global sections the base change map followed by $g_*v$ corresponds to $v$ under $\Gamma(Y,g_*-)\cong\Gamma(Y',-)$ and the pullback isomorphisms.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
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
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.sections_bcLambda (M H : Sheaves Y' n) (v : (coefficientPullback n σ').obj M ⟶ H) :
    (nativeSectionsPullbackIso n σ).hom.app ((CoefficientFibre.coefficientPushforward n g).obj M) ≫
      (nativeSections Y n).map ((bcΛ n g σ σ' hσ).app M ≫ (CoefficientFibre.coefficientPushforward n g).map v) ≫
      (pushSectionsIso n g).hom.app H =
    (pushSectionsIso n g).hom.app M ≫ (nativeSectionsPullbackIso n σ').hom.app M ≫
      (nativeSections Y' n).map v := by sorry
