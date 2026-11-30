-- Prove2me | Theorems.hex_be.hex_42.Thm_GlobalTheory_exists_tameGenAt_of_isPlaceOver
-- name    : GlobalTheory.exists_tameGenAt_of_isPlaceOver
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:53:21.572116+00:00
-- url     : https://prove2.me/theorems/be42b325-6e27-548a-8b86-0bb5c0738c71
-- title:
--   Global Theory: exists tame Gen At of is Place Over
-- statement:
--   The Global Theory construction uses the exists tame Gen At of is Place Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfIsPlaceOver.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfIsPlaceOver.lean#L8-L12

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_e0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfIsPlaceOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.exists_tameGenAt_of_isPlaceOver :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
      (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)),
      IsPlaceOver A v → ∃ γ : G E Ω, TameGenAt A γ := by sorry
