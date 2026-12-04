-- Prove2me | Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
-- name    : GlobalTheory.UT.MixedConv.level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:10:15.127822+00:00
-- url     : https://prove2.me/theorems/5cc0d9d4-70e8-570e-a749-a8f34e52fb83
-- title:
--   Mixed Conv: level
-- statement:
--   The Mixed Conv construction uses the level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CrossRelationGivesConvolutionRelation.lean#L157-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CrossRelationGivesConvolutionRelation.lean#L157-L240

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.MixedConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable {U} (E : EndU U)

theorem GlobalTheory.UT.MixedConv.level (j j' e : ℕ) {N : Type} [Fintype N] (ρ : N → R) (σ : N → H0 U.LG.L j) (σ' : N → H0 U.LG.L j')
    (f : N → ∀ α : D.toPre.X, D.toPre.SecB j α) (f' : N → ∀ α : D.toPre.X, D.toPre.SecB j' α)
    (hE : ∀ ν, U.ExpandsAt e j (σ ν) (f ν)) (hE' : ∀ ν, U.ExpandsAt e j' (σ' ν) (f' ν))
    (hrel : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good U.LG.L z J →
      ∑ ν, constVal (r ≫ G.hom) z (ρ ν) * (sval (σ ν) (r ≫ E.aG.left) z J * sval (σ' ν) r z J) = 0)
    (m : ∀ α, {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α} →
      LB.Sec (LB.LinComb D.toPre.P.L (mixφ D.toPre E.aB α) (mixε j j')))
    (hm : ∀ α p (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
      sval (m α p) r z J = ∑ ν, constVal (r ≫ D.toPre.P.A.hom) z (ρ ν) *
        (sval (f ν p.1.1) (r ≫ E.aB.left) z J * sval (f' ν p.1.2) r z J *
          (val (E.u p.1.1) r z J * val (cubB D.toPre (E.h p.1.1) p.1.2) r z J).val)) (α : D.toPre.X) :
    ∃ S : Finset {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α}, ∀ (Z : Scheme.{0})
      (r : Z ⟶ (thickObj R I e D.toPre.P.A).left) (z : Z) (J), Good D.toPre.P.L z J →
      (∀ i ∉ S, sval (m α i) (r ≫ (D.toPre.prBe I e).left) z J = 0) ∧
        ∑ i ∈ S, sval (m α i) (r ≫ (D.toPre.prBe I e).left) z J = 0 := by sorry
