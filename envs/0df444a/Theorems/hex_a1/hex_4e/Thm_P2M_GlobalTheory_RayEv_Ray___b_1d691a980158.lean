-- Prove2me | Theorems.hex_a1.hex_4e.Thm_P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
-- name    : P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:46:21.365881+00:00
-- url     : https://prove2.me/theorems/a14e142d-1306-5f99-923e-2cb111a17707
-- title:
--   P2 M Global Theory Ray Ev Ray   b 1d691a980158: P2 M Global Theory Ray Ev Ray   b 1d691a980158
-- statement:
--   The P2 M Global Theory Ray Ev Ray   b 1d691a980158 construction uses the P2 M Global Theory Ray Ev Ray   b 1d691a980158 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsLinearHomPull.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsLinearHomPull.lean#L97-L99

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicColimitOfIsNilpotent
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht GlobalTheory.TorusModel GlobalTheory.TorusExt GlobalTheory.Serre
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
attribute [instance] Ray.grp Ray.comm
open GlobalTheory.RayEv.Ray
variable {oa : D.OAct O} (Y : Ray oa)

theorem P2M_GlobalTheory_RayEv_Ray___b_1d691a980158 {T : Over (Sp R)} (x : T ⟶ Y.H) : (Y.Φ T x).b = x ≫ Y.q := by sorry

alias «GlobalTheory».«RayEv».«Ray».«Φ_b» := P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
