-- Prove2me | Theorems.hex_69.hex_61.Thm_GlobalTheory_ThK_PlaneEvSB_isLocallyConstant_indicator_one
-- name    : GlobalTheory.ThK.PlaneEvSB.isLocallyConstant_indicator_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:04.644982+00:00
-- url     : https://prove2.me/theorems/696120cf-d3a4-503c-9436-b50624ef863b
-- title:
--   Plane Ev SB: is Locally Constant indicator one
-- statement:
--   The Plane Ev SB construction uses the is Locally Constant indicator one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImage.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImage.lean#L63-L71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEvSB
variable {F : Type} [Field F] [NumberField F] {n d d₁ : ℕ}

theorem GlobalTheory.ThK.PlaneEvSB.isLocallyConstant_indicator_one {Z : Type} [TopologicalSpace Z] {W : Set Z} (hW : IsClopen W) :
    IsLocallyConstant (W.indicator (1 : Z → ℂ)) := by sorry
