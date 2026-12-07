-- Prove2me | Theorems.hex_54.hex_be.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_frob_comm
-- name    : WeilConjectures.CurveTrace.Trace.closedShriek_frob_comm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:37:27.944819+00:00
-- url     : https://prove2.me/theorems/54be67bc-d500-5206-b3e1-606b7f8eccc5
-- title:
--   The geometric lift of the closed part commutes with Frobenius
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c:X\to\operatorname{Spec}\kappa$ proper, $j_X:U\to X$ an open immersion and $i_Z:Z\to U$ a closed immersion with $Z$ proper over $\kappa$; write $X_{\bar\kappa}$, $Z_{\bar\kappa}$ for the base changes and $\sigma$ for the inverse of the arithmetic Frobenius (universe $0$). The map from the geometric open piece of the closed part to that of $U$ commutes with the Frobenius automorphisms.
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
variable (m : ℤ)

theorem WeilConjectures.CurveTrace.Trace.closedShriek_frob_comm :
    (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedLift c jX iZ =
      closedLift c jX iZ ≫ (compactGeometricFrobenius p c jX).hom := by sorry
