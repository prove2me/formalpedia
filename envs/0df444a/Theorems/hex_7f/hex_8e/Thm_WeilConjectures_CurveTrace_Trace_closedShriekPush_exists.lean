-- Prove2me | Theorems.hex_7f.hex_8e.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPush_exists
-- name    : WeilConjectures.CurveTrace.Trace.closedShriekPush_exists
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:36.95843+00:00
-- url     : https://prove2.me/theorems/7f8e57fa-2ce3-5c85-8685-7f2766f480d5
-- title:
--   The compactly supported complex of a closed pushforward, with Frobenius
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c:X\to\operatorname{Spec}\kappa$ proper, $j_X:U\to X$ an open immersion and $i_Z:Z\to U$ a closed immersion with $Z$ proper over $\kappa$; write $X_{\bar\kappa}$, $Z_{\bar\kappa}$ for the base changes and $\sigma$ for the inverse of the arithmetic Frobenius (universe $0$), and $P$ a bounded-below complex of $\mathbb Z/n$-module sheaves on $Z$. There is an isomorphism between the compactly supported complex on $X_{\bar\kappa}$ of $i_{Z*}P$ and the pushforward of that of $P$, compatible with the Frobenius maps.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]
variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.closedShriekPush_exists :
    ∃ Φ : shriekPullPlus n c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) m ≅
        (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.obj
          (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m),
      (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.map Φ.hom ≫
          closedBc n p c jX iZ (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) ≫
          (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.map
            (closedBetaZ n p c jX iZ P m) =
        shriekPullBetaPlus n p c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) m ≫ Φ.hom := by sorry
