-- Prove2me | Theorems.hex_5b.hex_b3.Thm_WeilConjectures_CurveTrace_Trace_closedTheta_sections
-- name    : WeilConjectures.CurveTrace.Trace.closedTheta_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:37:59.924181+00:00
-- url     : https://prove2.me/theorems/5bb31e62-9003-5643-9f52-777b9d904d9d
-- title:
--   Global sections of the Frobenius of the closed part
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c:X\to\operatorname{Spec}\kappa$ proper, $j_X:U\to X$ an open immersion and $i_Z:Z\to U$ a closed immersion with $Z$ proper over $\kappa$; write $X_{\bar\kappa}$, $Z_{\bar\kappa}$ for the base changes and $\sigma$ for the inverse of the arithmetic Frobenius (universe $0$). On global sections, the Frobenius endomorphism of the pushed-forward total resolution of the closed part corresponds, through $\Gamma(X_{\bar\kappa},g_*-)\cong\Gamma(Z_{\bar\kappa},-)$, to the Frobenius on the total resolution over $Z_{\bar\kappa}$.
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

theorem WeilConjectures.CurveTrace.Trace.closedTheta_sections :
    strictPullbackMap (nativeSections (geom c) n) (coefficientPullback n (inv (tauSigma p c)))
        (nativeSections (geom c) n) (nativeSectionsPullbackIso n (inv (tauSigma p c))).hom
        (closedPushedTotal n c jX iZ P m) _ _ (Iso.refl _) (closedTheta n p c jX iZ P m) ≫
        (pushedSectionsPlusIso n (closedGeomMap c jX iZ)
          (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)).hom =
      (pushedSectionsPlusIso n (closedGeomMap c jX iZ)
          (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)).hom ≫
        totalStrictMap n p (iZ ≫ jX ≫ c) (𝟙 Z) P m (totalPullNative n p (iZ ≫ jX ≫ c) (𝟙 Z) P m) := by sorry
