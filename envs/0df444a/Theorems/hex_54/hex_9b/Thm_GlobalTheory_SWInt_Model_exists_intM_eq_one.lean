-- Prove2me | Theorems.hex_54.hex_9b.Thm_GlobalTheory_SWInt_Model_exists_intM_eq_one
-- name    : GlobalTheory.SWInt.Model.exists_intM_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:24:12.004509+00:00
-- url     : https://prove2.me/theorems/549b9381-09ac-5e5c-bc87-b3aec1ea1588
-- title:
--   Model: exists int M eq one
-- statement:
--   The Model construction uses the exists int M eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L35-L43

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt GlobalTheory.SWInt.Model
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
omit [NumberField E]

theorem GlobalTheory.SWInt.Model.exists_intM_eq_one {νN : Measure (unipN σ J₂)} (h : IsNormN σ νN) (w g : UA σ J₂) :
    ∃ f, IntConv νN w f g ∧ intM νN w f g = 1 := by sorry
