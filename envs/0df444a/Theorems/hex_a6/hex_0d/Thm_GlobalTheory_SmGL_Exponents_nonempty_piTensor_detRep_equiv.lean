-- Prove2me | Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SmGL_Exponents_nonempty_piTensor_detRep_equiv
-- name    : GlobalTheory.SmGL.Exponents.nonempty_piTensor_detRep_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:35.836531+00:00
-- url     : https://prove2.me/theorems/a60d17d9-7129-5ace-bdb4-687785fa190f
-- title:
--   Exponents: nonempty pi Tensor det Rep equiv
-- statement:
--   The Exponents construction uses the nonempty pi Tensor det Rep equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetTensorEquivLeviCharacter.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetTensorEquivLeviCharacter.lean#L10-L18

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_48.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Exponents

theorem GlobalTheory.SmGL.Exponents.nonempty_piTensor_detRep_equiv (R β : Type) [CommRing R] [Fintype β] (c : β → Type)
    [∀ j, Fintype (c j)] [∀ j, DecidableEq (c j)] (χ : β → Rˣ →* ℂˣ) :
    Nonempty ((piTensor fun j => detRep (c j) (χ j)).Equiv (ofChar (leviChar c χ))) := by sorry
