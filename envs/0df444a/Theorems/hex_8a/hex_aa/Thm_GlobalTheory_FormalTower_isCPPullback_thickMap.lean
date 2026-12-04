-- Prove2me | Theorems.hex_8a.hex_aa.Thm_GlobalTheory_FormalTower_isCPPullback_thickMap
-- name    : GlobalTheory.FormalTower.isCPPullback_thickMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:45:18.810458+00:00
-- url     : https://prove2.me/theorems/8aaa4828-6802-5251-a9cf-147128ecd2a7
-- title:
--   Formal Tower: is CPPullback thick Map
-- statement:
--   The Formal Tower construction uses the is CPPullback thick Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyFormalUniformisationTower.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyFormalUniformisationTower.lean#L172-L176

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_bb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyBiTrivOfIsIntegrallyClosed
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_34.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsAffineOpen
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenPull
import Definitions.hex_d8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyFormalUniformisationTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FormalTower
variable {R : Type} [CommRing R] (I : Ideal R) (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
variable {I}

theorem GlobalTheory.FormalTower.isCPPullback_thickMap [IsDomain R] [IsCommMonObj G] {P : CP G} {e : ℕ} {P' : CP (thickObj R I e G)}
    {P'' : CP (thickObj R I (e + 1) G)} (h' : IsLevelCP I e P' P) (h'' : IsLevelCP I (e + 1) P'' P) :
    IsCPPullback P' P'' (thickTrans R I e) (thickMap R I e G) := by sorry
