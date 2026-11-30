-- Prove2me | Theorems.hex_a0.hex_fb.Thm_GlobalTheory_TypeTwo_EndTwist_isIrreducible_twist
-- name    : GlobalTheory.TypeTwo.EndTwist.isIrreducible_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:42:43.351344+00:00
-- url     : https://prove2.me/theorems/a0fb7471-ecf7-5071-8b6c-c4798e2fb7f8
-- title:
--   End Twist: is Irreducible twist
-- statement:
--   The End Twist construction uses the is Irreducible twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacTwistMapSurjective.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacTwistMapSurjective.lean#L30-L32

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeTwo GlobalTheory.TypeTwo.EndTwist
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem GlobalTheory.TypeTwo.EndTwist.isIrreducible_twist {ρ : Representation F G V} (h : ρ.IsIrreducible) (χ : G →* Fˣ) :
    (twist ρ χ).IsIrreducible := by sorry
