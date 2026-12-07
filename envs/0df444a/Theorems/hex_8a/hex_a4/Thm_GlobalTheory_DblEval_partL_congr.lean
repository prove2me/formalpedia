-- Prove2me | Theorems.hex_8a.hex_a4.Thm_GlobalTheory_DblEval_partL_congr
-- name    : GlobalTheory.DblEval.partL_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:04.058725+00:00
-- url     : https://prove2.me/theorems/8aa4a34e-0333-5176-8a7a-9610e38d5905
-- title:
--   Dbl Eval: part L congr
-- statement:
--   The Dbl Eval construction uses the part L congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairRestrictionFirst.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairRestrictionFirst.lean#L33-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_c9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMemStatement
import Definitions.hex_72.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperatorStatement
import Definitions.hex_f8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorLeftPartialPureStatement
import Definitions.hex_c7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorRightPartialPureStatement
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblEval
variable {A : Type} {κ κ₁ κ₂ κ' κ₁' κ₂' : Type}

theorem GlobalTheory.DblEval.partL_congr {T T' : ((κ → A) → ℂ) → (κ₁ → A) → ℂ} {Φ : (κ ⊕ κ' → A) → ℂ}
    (h : ∀ b : κ' → A, T (fun x => Φ (Sum.elim x b)) = T' (fun x => Φ (Sum.elim x b))) : partL T Φ = partL T' Φ := by sorry
