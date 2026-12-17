-- Prove2me | Theorems.hex_83.hex_dd.Thm_GlobalTheory_RunOnto_xi_det_of_isDetRoot
-- name    : GlobalTheory.RunOnto.xi_det_of_isDetRoot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:59.472528+00:00
-- url     : https://prove2.me/theorems/83dde995-6fd4-527c-b042-c4c1b4611ec3
-- title:
--   Run Onto: xi det of is Det Root
-- statement:
--   The Run Onto construction uses the xi det of is Det Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsParameterRunWithLawsAndPinsAtSpecialPrime.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsParameterRunWithLawsAndPinsAtSpecialPrime.lean#L33-L42

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OnWithOfIsEmpty
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNeOne
import Definitions.hex_8f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullOfXiRec
import Definitions.hex_aa.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsShortSeriesTwistCharOfTwistingIdeleChar
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
import Definitions.hex_f5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistHeckeCharacter
import Definitions.hex_88.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterRunWithLawsAndPinsAtSpecialPrime
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b4.hex_71.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_map
import Theorems.hex_42.hex_43.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_map
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.RunOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RunOnto.xi_det_of_isDetRoot {D : D7} {xi de : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ} (h : XiTilde xi de)
    (V : Formalism.BasicNotions.TH.HSp D) (g : Formalism.L2.Theta.GA D V) (x : (Formalism.L2.Theta.AE D)ˣ) (hx : Formalism.L2.Theta.IsDetRoot V g x) :
    xi (Matrix.GeneralLinearGroup.det (Formalism.L2.Theta.finHom V g)) =
      de (Units.map (Formalism.L2.Theta.finPart D).toMonoidHom x) := by sorry
