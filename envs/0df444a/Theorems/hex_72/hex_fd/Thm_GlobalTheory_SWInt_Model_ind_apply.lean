-- Prove2me | Theorems.hex_72.hex_fd.Thm_GlobalTheory_SWInt_Model_ind_apply
-- name    : GlobalTheory.SWInt.Model.ind_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:30:26.700591+00:00
-- url     : https://prove2.me/theorems/72fd6369-2ac4-5188-a840-049fb310697a
-- title:
--   Model: ind apply
-- statement:
--   The Model construction uses the ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecSpaceBotNeBot.lean#L24-L31

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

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

theorem GlobalTheory.SWInt.Model.ind_apply (w g : UA σ J₂) (𝓓 : Set (unipN σ J₂)) :
    (fun x : unipN σ J₂ => ind w g 𝓓 (w * x * g)) = 𝓓.indicator fun _ => 1 := by sorry
