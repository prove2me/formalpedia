-- Prove2me | Theorems.hex_62.hex_36.Thm_GlobalTheory_SWInt_Model_secSpace_bot_ne_bot
-- name    : GlobalTheory.SWInt.Model.secSpace_bot_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:54.371157+00:00
-- url     : https://prove2.me/theorems/6236e49c-45a3-56a8-ab5e-f6e5a28a0ab0
-- title:
--   Model: sec Space bot ne bot
-- statement:
--   The Model construction uses the sec Space bot ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L188-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L188-L195

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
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

theorem GlobalTheory.SWInt.Model.secSpace_bot_ne_bot {JV : Matrix (Fin m) (Fin m) E} {κ : Type} [Fintype κ]
    (om : UA σ JV × UA σ J₂ →* Module.End ℂ ((κ → AF F) → ℂ)) : secSpace om ⊥ ≠ ⊥ := by sorry
