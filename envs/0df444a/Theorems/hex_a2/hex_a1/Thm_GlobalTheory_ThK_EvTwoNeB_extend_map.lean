-- Prove2me | Theorems.hex_a2.hex_a1.Thm_GlobalTheory_ThK_EvTwoNeB_extend_map
-- name    : GlobalTheory.ThK.EvTwoNeB.extend_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:18.244513+00:00
-- url     : https://prove2.me/theorems/a2a1f8b1-2163-5b9e-96b6-0bbdaafcae0f
-- title:
--   Ev Two Ne B: extend map
-- statement:
--   The Ev Two Ne B construction uses the extend map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairPlaneDescent.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairPlaneDescent.lean#L62-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_82.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneFactorStatement
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitianStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_fb.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisHermitianUniqueStatement
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZeroStatement
import Definitions.hex_e1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchAStatement
import Definitions.hex_c9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMapStatement
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescent
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_e7.hex_07.Thm_GlobalTheory_RestrSchA_extend_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvTwoNeB

theorem GlobalTheory.ThK.EvTwoNeB.extend_map {α β M N : Type} {j : α → β} (hj : Function.Injective j) [Zero M] [Zero N] (g : M → N) (hg : g 0 = 0)
    (y : α → M) : (fun k => g (Function.extend j y 0 k)) = Function.extend j (fun i => g (y i)) 0 := by sorry
