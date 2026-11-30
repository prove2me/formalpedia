-- Prove2me | Theorems.hex_af.hex_63.Thm_GlobalTheory_TorsionTranslate_expandsAt_translate
-- name    : GlobalTheory.TorsionTranslate.expandsAt_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:42:53.748828+00:00
-- url     : https://prove2.me/theorems/af6336ed-3fab-5919-87e1-25d55098839c
-- title:
--   Torsion Translate: expands At translate
-- statement:
--   The Torsion Translate construction uses the expands At translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsAtTranslateTorsion.lean#L376-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsAtTranslateTorsion.lean#L376-L475

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
open TorusInvariance TorusCoord

theorem GlobalTheory.TorsionTranslate.expandsAt_translate (hGF : GlobalFnsSt) (k e : ℕ) (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ G)
    (gp : GtPt D.toPre (𝟙_ (Over (Spec (CommRingCat.of R))))) (hx : x ^ k = 1)
    (xe : Over.mk (thick R I e) ⟶ (Over.map (thick R I e)).obj (thickObj R I e G))
    (h₁ : xe ≫ fstG I e G = toUnit _ ≫ x) (h₂ : xe ≫ (U.gt e).pG = toUnit _ ≫ gp.b)
    (h₃ : ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe.left)
      (LB.pullGen D.toPre.P.L _ _ (gp.s χ) (toUnit (Over.mk (thick R I e))).left))
    (ν : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![eSec D.toPre.P.A, gp.b.left] (DegPre.lineε k)))
    (ν' : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![eSec G, x.left] (DegPre.lineε k)))
    (hν : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (z : Z) (J) (N),
        Good D.toPre.P.L z J → Good U.LG.L z N →
        val ν (r ≫ thick R I e) z J = val ν' (r ≫ thick R I e) z N *
          (wVal U e z J N (r ≫ eSec (thickObj R I e G)) ^ (k : ℤ) * wVal U e z J N (r ≫ xe.left) ^ (-(k : ℤ))))
    (uL : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![𝟙 G.left, (𝟙 G * (toUnit G ≫ x)).left] ![(k : ℤ), -(k : ℤ)]))
    (vL : ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ G) (z : T.left) (J), Good U.LG.L z J →
        val uL ρ.left z J = cubN (cubV U.cubG z J) k 1 (toUnit T ≫ x) ρ * val ν' (toUnit T).left z J)
    (uM : ∀ α, LB.Gen (LB.LinComb D.toPre.P.L (Sum.elim (D.toPre.famφB α)
      (fun i => (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left ≫ D.toPre.famφB α i)) (DegPre.deltaε k)))
    (vM : ∀ α (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ D.toPre.P.A) (z : T.left) (J), Good D.toPre.P.L z J →
        val (uM α) ρ.left z J = cubN (cubV D.toPre.cub z J) k 1 (toUnit T ≫ gp.b) ρ * val ν (toUnit T).left z J *
          (cubV D.toPre.cub z J (DVR.cP D.toPre T α) ρ (toUnit T ≫ gp.b))⁻¹ * val (gp.s α) (toUnit T).left z J)
    (σ σ' : H0 U.LG.L k) (f f' : ∀ α, D.toPre.SecB k α)
    (hσ : GeneratorPullback.SecRel U.LG.L _ _ σ' _ _ σ (𝟙 G * (toUnit G ≫ x)).left _ _ uL)
    (hf : ∀ α, GeneratorPullback.SecRel D.toPre.P.L _ _ (f' α) _ _ (f α) (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left _ _ (uM α))
    (hE : U.ExpandsAt e k σ f) : U.ExpandsAt e k σ' f' := by sorry
