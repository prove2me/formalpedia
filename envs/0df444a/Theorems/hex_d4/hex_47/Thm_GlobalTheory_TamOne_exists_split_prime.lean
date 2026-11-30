-- Prove2me | Theorems.hex_d4.hex_47.Thm_GlobalTheory_TamOne_exists_split_prime
-- name    : GlobalTheory.TamOne.exists_split_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:00:33.363928+00:00
-- url     : https://prove2.me/theorems/d447683b-be70-5d80-a990-d552001d98b2
-- title:
--   Tam One: exists split prime
-- statement:
--   The Tam One construction uses the exists split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L98-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L98-L150

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation3 "K⁺" => maximalRealSubfield E
attribute [local instance] galGroup_int

theorem GlobalTheory.TamOne.exists_split_prime (hU : GlobalTheory.UCls.Unr E) (v : HeightOneSpectrum (𝓞 K⁺))
    (hv : ¬ (extIdeal (E := E) v).IsPrime) :
    ∃ P : Ideal (𝓞 E), P.IsMaximal ∧
      P ⊔ P.comap (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) = ⊤ ∧
      extIdeal v = P ⊓ P.comap (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) ∧
      Nonempty ((𝓞 K⁺ ⧸ v.asIdeal) ≃+* (𝓞 E ⧸ P)) := by sorry
