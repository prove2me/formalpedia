-- Prove2me | Theorems.hex_ad.hex_9a.Thm_GlobalTheory_exists_scale_integral_not_le_maximal
-- name    : GlobalTheory.exists_scale_integral_not_le_maximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:07.568774+00:00
-- url     : https://prove2.me/theorems/ad9a49c3-aeb2-5252-9f7c-cb9fa00e9373
-- title:
--   Global Theory: exists scale integral not le maximal
-- statement:
--   The Global Theory construction uses the exists scale integral not le maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaleFractionalIdealIntegralAvoidMaximals.lean#L9-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaleFractionalIdealIntegralAvoidMaximals.lean#L9-L118

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory

theorem GlobalTheory.exists_scale_integral_not_le_maximal :
  ∀ (E : Type) [Field E] [NumberField E] (I : Submodule (𝓞 E) E), I.FG → I ≠ ⊥ →
    ∀ (ι : Type) [Fintype ι] (Q : ι → Ideal (𝓞 E)), (∀ i, (Q i).IsMaximal) →
    ∃ s : E, s ≠ 0 ∧ (∀ a ∈ I, IsIntegral ℤ (s * a)) ∧ ∀ i, ∃ a ∈ I, ∃ o : 𝓞 E, (o : E) = s * a ∧ o ∉ Q i := by sorry
