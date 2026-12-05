-- Prove2me | Theorems.hex_57.hex_99.Thm_WeilConjectures_Etale_nativeFinite_kappa_higherGlobalSection_deg
-- name    : WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:34:09.399612+00:00
-- url     : https://prove2.me/theorems/5799510f-dd94-5927-9cb2-276308644549
-- title:
--   The composite $\kappa$ on global sections in degree $n+1$
-- statement:
--   For finite $p$, any $q$, a sheaf $F$ with injective resolution $R$ and $z\in H^{n+1}(P,F)$, $\kappa$ sends the global section class of $z$ for $qp$ to the global section class of `HFiniteEquiv`$(p)^{-1}z$ for $q$.
--   For finite $p:P\to Q$ and $q:Q\to S$, $\kappa$ is the composite $R(qp)_*F\cong Rq_*Rp_*F\cong Rq_*p_*F$ read in cohomology through chosen injective resolutions.
--   `HFiniteEquiv f` is the identification $H^n(X,F)\cong H^n(Y,f_*F)$ for a finite morphism $f:X\to Y$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.55.2 (tag 03QP), p. 83 (cohomology along a finite morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_deg
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ) (z : F.H (n + 1)) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((n + 1 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) (n + 1)).symm
    let b := rightDerivedPlusReadNatIso G (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso q (n + 1)).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) (n + 1) (extPrecompIso eP F (n + 1) z)) =
    higherGlobalSection q (n + 1)
      (extPrecompIso eQ (Pp.obj F) (n + 1) ((HFiniteEquiv p F (n + 1)).symm z)) := by sorry
