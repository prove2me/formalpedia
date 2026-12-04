-- Prove2me | Theorems.hex_ab.hex_d4.Thm_GlobalTheory_PowTorusCoord_weight_box
-- name    : GlobalTheory.PowTorusCoord.weight_box
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:50:54.6249+00:00
-- url     : https://prove2.me/theorems/abd44a13-01e6-59c8-9812-6e17b0e68d1f
-- title:
--   Pow Torus Coord: weight box
-- statement:
--   The Pow Torus Coord construction uses the weight box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GmCharPow.lean#L175-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GmCharPow.lean#L175-L214

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPowGrpBaseChange
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsMonHomOfComm
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
  {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of R)} {G G' : Over S} [GrpObj G] [GrpObj G']
  (p : (Over.map s).obj G ⟶ D.P.A) (p' : (Over.map s).obj G' ⟶ D'.P.A) (σ : Fin j → (G' ⟶ G))
  (hσ : ∀ i, IsMonHom (σ i)) (hp : ∀ i, p' ≫ pD.pw.pr i = (Over.map s).map (σ i) ≫ p) {χ : D'.X}
  {a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' χ) Oinvε)}
  {t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe χ i)) Oinvε)}
  (H : BoxMaps pD p p' (fun i => (Over.map s).map (σ i)) hp χ a t)
include hσ H

theorem GlobalTheory.PowTorusCoord.weight_box (κ : splitTorus S D.X ⟶ G) (κ' : splitTorus S D'.X ⟶ G')
    (hκ : ∀ i, κ' ≫ σ i = torusMap S (incl pD.xe i) ≫ κ)
    (aO : (Over.map s).map (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']) ≫ p' =
      (Over.map s).map (snd (splitTorus S D'.X) G') ≫ p')
    (hw : ∀ i, LB.Gen.Corr D.P.L _ _ _ _
      (LB.pullGen D.P.L _ _ (t i) (lift (fst (splitTorus S D.X) G ≫ κ) (snd _ _) ≫ μ[G]).left)
      (LB.mulGen D.P.L _ _ _ _ (charGen D.X G D.P.L (pD.xe χ i))
        (LB.pullGen D.P.L _ _ (t i) (snd (splitTorus S D.X) G).left))) :
    LB.Gen.Corr D'.P.L _ _ _ _
      (LB.pullGen D'.P.L _ _ a (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']).left)
      (LB.mulGen D'.P.L _ _ _ _ (charGen D'.X G' D'.P.L χ)
        (LB.pullGen D'.P.L _ _ a (snd (splitTorus S D'.X) G').left)) := by sorry
