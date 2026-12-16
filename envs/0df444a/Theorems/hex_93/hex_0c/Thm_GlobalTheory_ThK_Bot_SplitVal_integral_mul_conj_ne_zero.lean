-- Prove2me | Theorems.hex_93.hex_0c.Thm_GlobalTheory_ThK_Bot_SplitVal_integral_mul_conj_ne_zero
-- name    : GlobalTheory.ThK.Bot.SplitVal.integral_mul_conj_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:32:55.512491+00:00
-- url     : https://prove2.me/theorems/930cc279-c6f3-5cc3-847b-991722a0a87a
-- title:
--   Split Val: integral mul conj ne zero
-- statement:
--   The Split Val construction uses the integral mul conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralLocalFactorization.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralLocalFactorization.lean#L32-L49

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosets
import Definitions.hex_0a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumQuotientTransportStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightInvariantEqSumOpenSubgroupCosetsStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingUnramifiedHeckeEigenStatement
import Definitions.hex_23.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingZetaValueStatement
import Definitions.hex_81.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalUnramifiedIntegralValueStatement
import Definitions.hex_73.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorUnramifiedCharacterStatement
import Definitions.hex_07.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralLocalFactorization
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.SplitVal

theorem GlobalTheory.ThK.Bot.SplitVal.integral_mul_conj_ne_zero {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    [MeasurableSpace (κ → AF F)] [hB : BorelSpace (κ → AF F)] (m : Measure (κ → AF F)) (hm : m.IsAddHaarMeasure)
    {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) (h0 : Φ ≠ 0) : ∫ x, Φ x * starRingEnd ℂ (Φ x) ∂m ≠ 0 := by sorry
