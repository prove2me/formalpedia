-- Prove2me | Theorems.hex_60.hex_ae.Thm_GlobalTheory_DiagonalAmple_isAmpleLB_of_cls_eq_lam
-- name    : GlobalTheory.DiagonalAmple.isAmpleLB_of_cls_eq_lam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:48:42.163969+00:00
-- url     : https://prove2.me/theorems/60ae5793-6425-5fe4-9bb3-ae14566b4d2a
-- title:
--   Diagonal Ample: is Ample LB of cls eq lam
-- statement:
--   The Diagonal Ample construction uses the is Ample LB of cls eq lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsProjOverOfAmpleNearFibres.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsProjOverOfAmpleNearFibres.lean#L24-L46

import Mathlib
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperAndExistsIsAmpleLB
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenThetaAbelianVariety
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivPullCompIff
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfAmpleNearFibres
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.DiagonalAmple

theorem GlobalTheory.DiagonalAmple.isAmpleLB_of_cls_eq_lam {K : Type} [Field K] (B : Over (Sp K)) [GrpObj B] (hB : IsAbelianScheme B)
    {L N : LB B.left} (hL : L.IsLB) (hA : Out.RelAmple B L) (hN : N.IsLB)
    (e : cls N hN = lam (cls L hL) (𝟙 B) (𝟙 B)) : IsAmpleLB N := by sorry
