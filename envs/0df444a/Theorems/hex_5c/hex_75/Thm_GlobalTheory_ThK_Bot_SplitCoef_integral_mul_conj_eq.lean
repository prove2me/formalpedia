-- Prove2me | Theorems.hex_5c.hex_75.Thm_GlobalTheory_ThK_Bot_SplitCoef_integral_mul_conj_eq
-- name    : GlobalTheory.ThK.Bot.SplitCoef.integral_mul_conj_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:31:48.805077+00:00
-- url     : https://prove2.me/theorems/5c75f316-0481-5ba6-9596-1bf151676bfe
-- title:
--   Split Coef: integral mul conj eq
-- statement:
--   The Split Coef construction uses the integral mul conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDoublingZetaValue.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDoublingZetaValue.lean#L46-L56

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_49.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingIntegralUnramifiedStatement
import Definitions.hex_d4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupportStatement
import Definitions.hex_48.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumLatticeIndicatorStatement
import Definitions.hex_0d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingZetaValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.SplitCoef

theorem GlobalTheory.ThK.Bot.SplitCoef.integral_mul_conj_eq {α : Type} [MeasurableSpace α] {m : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f m) :
    ∫ x, f x * starRingEnd ℂ (f x) ∂m = (((∫⁻ x, ‖f x‖ₑ ^ 2 ∂m).toReal : ℝ) : ℂ) := by sorry
