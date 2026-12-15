-- Prove2me | Theorems.hex_92.hex_67.Thm_P2M_GlobalTheory_RayEv_Transport_gs_to__59b77e0b42c1
-- name    : P2M_GlobalTheory_RayEv_Transport_gs_to__59b77e0b42c1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:17:27.320117+00:00
-- url     : https://prove2.me/theorems/9267a7b1-6402-5172-a40c-eb14eb0b575e
-- title:
--   P2 M Global Theory Ray Ev Transport gs to  59b77e0b42c1: P2 M Global Theory Ray Ev Transport gs to  59b77e0b42c1
-- statement:
--   The P2 M Global Theory Ray Ev Transport gs to  59b77e0b42c1 construction uses the P2 M Global Theory Ray Ev Transport gs to  59b77e0b42c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValidGaugeImpliesValid.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValidGaugeImpliesValid.lean#L134-L139

import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_c3.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PreUniformization
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPointStatement
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.Transport
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal R) D A G)
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oa : D.toPre.OAct O} (Y : Ray oa)
variable {U Y}
variable [IsNoetherianRing R] [hc : IsAdicComplete (maximalIdeal R) R]
omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] hc

theorem P2M_GlobalTheory_RayEv_Transport_gs_to__59b77e0b42c1 {W J : Type} [CommRing W] [CommRing J] (κ : W →+* J) (y : Sp J) (t : W) :
    gs (spMap κ) y ⊤ (toΓ W t) = gs (𝟙 (Sp J)) y ⊤ (toΓ J (κ t)) := by sorry

alias «GlobalTheory».«RayEv».«Transport».«gs_toΓ» := P2M_GlobalTheory_RayEv_Transport_gs_to__59b77e0b42c1
