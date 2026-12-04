-- Prove2me | Theorems.hex_60.hex_0b.Thm_Formalism_IndefR_Obj_SlopeGeometry_Xn_eq
-- name    : Formalism.IndefR.Obj.SlopeGeometry.Xn_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:47.672189+00:00
-- url     : https://prove2.me/theorems/600bda68-3cee-50d7-94af-ff2544fe1cb4
-- title:
--   Slope Geometry: Xn eq
-- statement:
--   The Slope Geometry construction uses the Xn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L431-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L431-L431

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree Formalism.IndefR.Links IxMeans IxMeans.MeansTie IxMeans.MeansTie2
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb)
variable (D : D7) (P : SlopeBoundParameters) (i : Fin D.R.m)
variable (r4 : ℝ) {ι : Type} [Fintype ι] (sl : ι → ℝ)

theorem Formalism.IndefR.Obj.SlopeGeometry.Xn_eq : Xn D P i r4 = (100 + 9 * |r4|) * P.LL0 * ∑ τ, ∑ n, |upR D P i τ n| := by sorry
