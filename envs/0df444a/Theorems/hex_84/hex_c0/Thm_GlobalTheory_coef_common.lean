-- Prove2me | Theorems.hex_84.hex_c0.Thm_GlobalTheory_coef_common
-- name    : GlobalTheory.coef_common
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:16:38.63616+00:00
-- url     : https://prove2.me/theorems/84c03c3a-df96-585d-9597-de9b45762cac
-- title:
--   Global Theory: coef common
-- statement:
--   The Global Theory construction uses the coef common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefSpanFinset.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefSpanFinset.lean#L23-L51

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefSpanFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.coef_common (l : ℕ) [Fact l.Prime] (c₁ c₂ : Coef l) :
    ∃ c₃ : Coef l, c₁.O ≤ c₃.O ∧ c₂.O ≤ c₃.O := by sorry
