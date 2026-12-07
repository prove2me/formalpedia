-- Prove2me | Theorems.hex_90.hex_a2.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_f
-- name    : WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:56:56.442891+00:00
-- url     : https://prove2.me/theorems/90a2c87a-625a-5fb1-ab95-e1725375944f
-- title:
--   Components of the pulled-back sections map
-- statement:
--   Let $u:S\to T$ be an isomorphism (universe $0$), $F$ on $T_{ét}$, $H$ on $S_{ét}$ and $a:u^{*}F\to H$. In degree $q$, the map of global sections of Godement resolutions induced by $u$ and $a$ is pullback of sections, followed by sections of the base change of the Godement resolution and of the map induced by $a$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_95.Def_WeilConjectures_CurveTrace_TwistRootPullbackComposition

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Godement
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb
variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]
variable {S T : Scheme.{0}} (u : S ⟶ T) [IsIso u]

theorem WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f (F : SmallEtaleAbelianSheaf T) {H : SmallEtaleAbelianSheaf S}
    (a : (smallEtalePullback u).obj F ⟶ H) (q : ℤ) :
    (strictPullbackCoefficient u F a).hom.f q =
      (sectionsPullback u).app ((Normalized.extended T F).X q) ≫
        (CompactSupportModel.sectionsFunctor (X := S)).map ((pulledBaseChange u F).f q) ≫
        (CompactSupportModel.sectionsFunctor (X := S)).map
          ((extendMap ((Normalized.complexFunctor S).map a) ComplexShape.embeddingUpNat).f q) := by sorry
