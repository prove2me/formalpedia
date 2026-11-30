-- Prove2me | Theorems.hex_80.hex_df.Thm_GlobalTheory_Shin_HCChar_hc_isChar
-- name    : GlobalTheory.Shin.HCChar.hc_isChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:53.033498+00:00
-- url     : https://prove2.me/theorems/80df510f-a01f-4fe1-bb48-c849884b745e
-- title:
--   HCChar: hc is Char
-- statement:
--   The HCChar construction uses the hc is Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLIsCharacter.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLIsCharacter.lean#L14-L40

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldInducedClassFunction
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_e3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HCChar

theorem GlobalTheory.Shin.HCChar.hc_isChar : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ), IsChar ℂ ℂ α → IsChar ℂ ℂ β → IsChar ℂ ℂ (hc a b α β n) := by sorry
