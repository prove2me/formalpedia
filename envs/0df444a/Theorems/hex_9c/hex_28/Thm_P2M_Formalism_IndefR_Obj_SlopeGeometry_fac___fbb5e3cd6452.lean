-- Prove2me | Theorems.hex_9c.hex_28.Thm_P2M_Formalism_IndefR_Obj_SlopeGeometry_fac___fbb5e3cd6452
-- name    : P2M_Formalism_IndefR_Obj_SlopeGeometry_fac___fbb5e3cd6452
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:24.429652+00:00
-- url     : https://prove2.me/theorems/9c28ec0b-81df-5448-a7db-7f90b38f81d3
-- title:
--   P2 M Formalism Indef R Obj Slope Geometry fac   fbb5e3cd6452: P2 M Formalism Indef R Obj Slope Geometry fac   fbb5e3cd6452
-- statement:
--   The P2 M Formalism Indef R Obj Slope Geometry fac   fbb5e3cd6452 construction uses the P2 M Formalism Indef R Obj Slope Geometry fac   fbb5e3cd6452 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L696-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L696-L696

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.L2.Pj IxMeans IxMeans.MeansTie IxMeans.MeansTie2
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat) (hd : NeZero D.host.d)
  {Q : Par D} (Γ : GeoIn Q (faceLiftPage R F I J hd)) (r4 : ℝ)
variable (i : Fin D.R.m)

theorem P2M_Formalism_IndefR_Obj_SlopeGeometry_fac___fbb5e3cd6452 : (faceLiftFactor R F I (geoJ R F I J hd Γ r4) hd i).ρ = rhoB D (faceLiftPage R F I J hd) i := by sorry

alias «Formalism».«IndefR».«Obj».«SlopeGeometry».«fac_ρ» := P2M_Formalism_IndefR_Obj_SlopeGeometry_fac___fbb5e3cd6452
