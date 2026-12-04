-- Prove2me | Theorems.hex_84.hex_0d.Thm_Formalism_IndefR_Obj_SlopeGeometry_slC_tendsto
-- name    : Formalism.IndefR.Obj.SlopeGeometry.slC_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:20.415976+00:00
-- url     : https://prove2.me/theorems/840d912f-bdb7-5d9d-b56e-2c8ce983ccf3
-- title:
--   Slope Geometry: sl C tendsto
-- statement:
--   The Slope Geometry construction uses the sl C tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L520-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L520-L522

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
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.L2.Indef.Tree IxMeans IxMeans.MeansTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Q : Par D} (P : SlopeBoundParameters) (S : SharpGeo Q (Msh D P)) (i : Fin D.R.m)

theorem Formalism.IndefR.Obj.SlopeGeometry.slC_tendsto (B : MbarIn P S i) (Z : Cmp P S i) :
    Tendsto (fun s => B.top Z s / (((Dn D : ℝ) + 1) * B.dg Z s)) (𝓝[>] 0) (𝓝 (slC P S i B Z)) := by sorry
