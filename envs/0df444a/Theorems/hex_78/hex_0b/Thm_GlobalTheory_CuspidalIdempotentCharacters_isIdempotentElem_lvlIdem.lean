-- Prove2me | Theorems.hex_78.hex_0b.Thm_GlobalTheory_CuspidalIdempotentCharacters_isIdempotentElem_lvlIdem
-- name    : GlobalTheory.CuspidalIdempotentCharacters.isIdempotentElem_lvlIdem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:26.425132+00:00
-- url     : https://prove2.me/theorems/780b53cb-0b95-5789-8d76-914d36dfa622
-- title:
--   Cuspidal Idempotent Characters: is Idempotent Elem lvl Idem
-- statement:
--   The Cuspidal Idempotent Characters construction uses the is Idempotent Elem lvl Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L61-L76

import Mathlib
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspidalIdempotentCharacters
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem GlobalTheory.CuspidalIdempotentCharacters.isIdempotentElem_lvlIdem [CharZero K] (τ : Representation K G W) (H : Subgroup G) (ψ : H →* Kˣ) :
    IsIdempotentElem (τ.asAlgebraHom (lvlIdem H ψ)) := by sorry
