-- Prove2me | Theorems.hex_54.hex_ef.Thm_GlobalTheory_ArchIdeleDecay_integrable_decay
-- name    : GlobalTheory.ArchIdeleDecay.integrable_decay
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:27:07.788467+00:00
-- url     : https://prove2.me/theorems/54ef0120-f24d-57b0-a8d7-b6f7355ac3eb
-- title:
--   Arch Idele Decay: integrable decay
-- statement:
--   The Arch Idele Decay construction uses the integrable decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecay.lean#L224-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecay.lean#L224-L253

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchIdeleDecay
open MeasureTheory Measure Set
open scoped ENNReal
attribute [local instance] secondCountable_unitsC borel_unitsC
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.ArchIdeleDecay.integrable_decay (k : ℕ) :
    Integrable (decay (ι := ι) (k + 1) ((2 * k + 3) * Fintype.card ι)) (unitsHaar ι) := by sorry
