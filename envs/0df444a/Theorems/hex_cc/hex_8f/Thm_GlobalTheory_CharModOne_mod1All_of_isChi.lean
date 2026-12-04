-- Prove2me | Theorems.hex_cc.hex_8f.Thm_GlobalTheory_CharModOne_mod1All_of_isChi
-- name    : GlobalTheory.CharModOne.mod1All_of_isChi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:05:02.16733+00:00
-- url     : https://prove2.me/theorems/cc8f5948-017d-5d2f-8786-5a1b781f3330
-- title:
--   Char Mod One: mod1 All of is Chi
-- statement:
--   The Char Mod One construction uses the mod1 All of is Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterModulusOneAllEmbeddings.lean#L126-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterModulusOneAllEmbeddings.lean#L126-L203

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.CharModOne
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CharModOne.mod1All_of_isChi : ∀ (D : D7) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ 𝔞 : TaylorLogMetric.IdE D, TaylorLogMetric.N1 D 𝔞 →
    StandardLatticesGL3.Mod1All (χ 𝔞) := by sorry
