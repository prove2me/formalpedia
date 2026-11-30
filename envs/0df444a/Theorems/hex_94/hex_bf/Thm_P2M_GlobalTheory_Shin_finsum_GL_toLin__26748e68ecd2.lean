-- Prove2me | Theorems.hex_94.hex_bf.Thm_P2M_GlobalTheory_Shin_finsum_GL_toLin__26748e68ecd2
-- name    : P2M_GlobalTheory_Shin_finsum_GL_toLin__26748e68ecd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:41:52.771239+00:00
-- url     : https://prove2.me/theorems/94bfc9ed-b8fd-41f0-86a1-32e69c33e66a
-- title:
--   P2 M Global Theory Shin finsum GL to Lin  26748e68ecd2: P2 M Global Theory Shin finsum GL to Lin  26748e68ecd2
-- statement:
--   The P2 M Global Theory Shin finsum GL to Lin  26748e68ecd2 construction uses the P2 M Global Theory Shin finsum GL to Lin  26748e68ecd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumCuspMulStarChG.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumCuspMulStarChG.lean#L10-L24

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_37.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobius
import Definitions.hex_bf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumCuspMulStarChG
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
open GlobalTheory GlobalTheory.Shin

theorem P2M_GlobalTheory_Shin_finsum_GL_toLin__26748e68ecd2 {F : Type} [Field F] (m : ℕ) (f : Module.End F (Fin m → F) → ℂ) :
    ∑ᶠ x : GL (Fin m) F, f (Matrix.toLin' (x : Matrix (Fin m) (Fin m) F)) =
      ∑ᶠ g ∈ {g : Module.End F (Fin m → F) | IsUnit g}, f g := by sorry

alias «GlobalTheory».«Shin».«finsum_GL_toLin'» := P2M_GlobalTheory_Shin_finsum_GL_toLin__26748e68ecd2
