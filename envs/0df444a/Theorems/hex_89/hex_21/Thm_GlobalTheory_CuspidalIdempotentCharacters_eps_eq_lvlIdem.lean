-- Prove2me | Theorems.hex_89.hex_21.Thm_GlobalTheory_CuspidalIdempotentCharacters_eps_eq_lvlIdem
-- name    : GlobalTheory.CuspidalIdempotentCharacters.eps_eq_lvlIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:02.457822+00:00
-- url     : https://prove2.me/theorems/892101c4-fe1d-5dbd-bffe-b50945f1f95c
-- title:
--   Cuspidal Idempotent Characters: eps eq lvl Idem
-- statement:
--   The Cuspidal Idempotent Characters construction uses the eps eq lvl Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L39-L50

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

theorem GlobalTheory.CuspidalIdempotentCharacters.eps_eq_lvlIdem (H : Subgroup G) (ψ : H →* Kˣ) :
    Formalism.MainNotions.PrimeDegreeVariant.eps (⟨H, ψ⟩ : Formalism.MainNotions.PrimeDegreeVariant.Pair K G) = lvlIdem H ψ := by sorry
