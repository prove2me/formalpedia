-- Prove2me | Theorems.hex_ca.hex_ab.Thm_GlobalTheory_ClosedPol_pol_of_second_quotient
-- name    : GlobalTheory.ClosedPol.pol_of_second_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:44:37.224777+00:00
-- url     : https://prove2.me/theorems/caab8080-53bc-561d-a513-348bf6855a90
-- title:
--   Closed Pol: pol of second quotient
-- statement:
--   The Closed Pol construction uses the pol of second quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolOfSecondQuotient.lean#L108-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolOfSecondQuotient.lean#L108-L135

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ClosedPol

theorem GlobalTheory.ClosedPol.pol_of_second_quotient {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {X X' : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
    {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] [ConnectedSpace G.left] (Q : TQ G X) {P : CP G}
    (D : Q.Desc P) {B₁ : Over (Spec (CommRingCat.of A))} [GrpObj B₁] [IsProper B₁.hom] (q : G ⟶ B₁)
    (i : splitTorus _ X' ⟶ G) [hq : IsMonHom q] [hi : IsMonHom i] [Flat q.left] [Surjective q.left]
    [QuasiCompact q.left] (ker : IsPullback i (toUnit _) q (η[B₁])) {S : Scheme.{0}} [IsAffine S]
    {f : Spec (CommRingCat.of A) ⟶ S} {B : Over S} [GrpObj B] [IsCommMonObj B] (M : CP B) {b : B₁.left ⟶ B.left}
    (hb : IsGrpPullback B₁ B f b) {hw w} (H : IsCPMap P M f (q.left ≫ b) hw w)
    (hM : RelAmple B M.L.L ∧ KTriv B M.L.L) : RelAmple Q.B D.M.L.L ∧ KTriv Q.B D.M.L.L := by sorry
