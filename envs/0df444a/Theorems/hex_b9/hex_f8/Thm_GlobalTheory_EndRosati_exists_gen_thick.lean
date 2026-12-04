-- Prove2me | Theorems.hex_b9.hex_f8.Thm_GlobalTheory_EndRosati_exists_gen_thick
-- name    : GlobalTheory.EndRosati.exists_gen_thick
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:45.348566+00:00
-- url     : https://prove2.me/theorems/b9f84c64-7ddf-5607-bf2d-9481d1790be7
-- title:
--   End Rosati: exists gen thick
-- statement:
--   The End Rosati construction uses the exists gen thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RosatiAdjointAbelianPartAndClassifyingMapLinear.lean#L106-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RosatiAdjointAbelianPartAndClassifyingMapLinear.lean#L106-L155

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G)
variable (e : ℕ) {f g : G ⟶ G} [IsMonHom f] [IsMonHom g] {a b : D.toPre.P.A ⟶ D.toPre.P.A} [IsMonHom a] [IsMonHom b]
  (hf : (Over.pullback (thick R I e)).map f ≫ (U.gt e).q = (U.gt e).q ≫ (Over.pullback (thick R I e)).map a)
  (hg : (Over.pullback (thick R I e)).map g ≫ (U.gt e).q = (U.gt e).q ≫ (Over.pullback (thick R I e)).map b)
include hf hg

theorem GlobalTheory.EndRosati.exists_gen_thick [ConnectedSpace (thickObj R I e G).left]
    (sj : Function.Surjective (G ⊗ G ⊗ G).hom.appTop.hom)
    (u : LB.Gen (LB.LinComb U.LG.L (rosatiφ G f g) rosatiε)) (hu : u.IsGen)
    (h₀ : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u (zero2 G)) (LB.oneGen U.LG.L)) :
    ∃ t : LB.Gen (LB.LinComb D.toPre.P.L (fun k => pullback.fst (D.toPre.P.A ⊗ D.toPre.P.A).hom (thick R I e) ≫
      rosatiφ D.toPre.P.A a b k) rosatiε), t.IsGen := by sorry
