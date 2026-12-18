-- Prove2me | Theorems.hex_90.hex_47.Thm_GlobalTheory_ThK_Bot_Euler_cpow_prod
-- name    : GlobalTheory.ThK.Bot.Euler.cpow_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:25:32.227574+00:00
-- url     : https://prove2.me/theorems/904724e9-c2a2-5578-a6a9-415a9df7fad1
-- title:
--   Euler: cpow prod
-- statement:
--   The Euler construction uses the cpow prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralUnfolding.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralUnfolding.lean#L98-L105

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroupStatement
import Definitions.hex_35.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariantStatement
import Definitions.hex_b0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralConvergentStatement
import Definitions.hex_5f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralFormulaStatement
import Definitions.hex_2f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionInvariantStatement
import Definitions.hex_f9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuousStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.Euler

theorem GlobalTheory.ThK.Bot.Euler.cpow_prod {ι : Type} (T : Finset ι) (a : ι → ℝ≥0) (z : ℂ) :
    (((∏ v ∈ T, a v : ℝ≥0) : ℝ) : ℂ) ^ z = ∏ v ∈ T, ((a v : ℝ) : ℂ) ^ z := by sorry
