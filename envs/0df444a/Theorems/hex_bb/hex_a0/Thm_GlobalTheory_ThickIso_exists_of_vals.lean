-- Prove2me | Theorems.hex_bb.hex_a0.Thm_GlobalTheory_ThickIso_exists_of_vals
-- name    : GlobalTheory.ThickIso.exists_of_vals
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:46:08.66639+00:00
-- url     : https://prove2.me/theorems/bba0a7d7-8249-4387-bcbb-a08f41a2a820
-- title:
--   Thick Iso: exists of vals
-- statement:
--   The Thick Iso construction uses the exists of vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L69-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L69-L108

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}

theorem GlobalTheory.ThickIso.exists_of_vals {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (g : GtCoord I D e G) {T : Over (Spec (CommRingCat.of R))}
    (σ : T.left ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (hσ : σ ≫ thick R I e = T.hom) (b : T ⟶ D.P.A)
    (φ : D.X → Fin 4 → (T.left ⟶ D.P.A.left)) (hφ : ∀ χ k, φ χ k = D.Oφ b χ k)
    (s : ∀ χ, LB.Gen (LB.LinComb D.P.L (φ χ) Oinvε)) (hs : ∀ χ, (s χ).IsGen)
    (hm : ∀ χ χ' y J, Good D.P.L y J → val (s (χ + χ')) (𝟙 _) y J * cubV D.cub y J (cP D T χ) (cP D T χ') b =
      val (s χ) (𝟙 _) y J * val (s χ') (𝟙 _) y J) :
    ∃ x : T.left ⟶ (thickObj R I e G).left, b.left = x ≫ g.pG.left ∧
      ∀ χ (V : Scheme.{0}) (r : V ⟶ T.left) (v : V) (J), Good D.P.L v J →
        val (g.t χ) (r ≫ x) v J = val (s χ) r v J := by sorry
