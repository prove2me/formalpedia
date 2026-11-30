-- Prove2me | Theorems.hex_a4.hex_65.Thm_GlobalTheory_TamOne_complexConj_smul_ideal
-- name    : GlobalTheory.TamOne.complexConj_smul_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:00:32.501385+00:00
-- url     : https://prove2.me/theorems/a465121c-a65c-56d2-9a04-d2639ce69813
-- title:
--   Tam One: complex Conj smul ideal
-- statement:
--   The Tam One construction uses the complex Conj smul ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L91-L96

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

theorem GlobalTheory.TamOne.complexConj_smul_ideal (P : Ideal (𝓞 E)) :
    IsCMField.complexConj E • P = P.comap (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) := by sorry
