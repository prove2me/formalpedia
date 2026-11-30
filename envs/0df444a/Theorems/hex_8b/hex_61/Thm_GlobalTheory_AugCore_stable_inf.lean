-- Prove2me | Theorems.hex_8b.hex_61.Thm_GlobalTheory_AugCore_stable_inf
-- name    : GlobalTheory.AugCore.stable_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:28:59.353049+00:00
-- url     : https://prove2.me/theorems/8b6121cf-714a-50d6-a6de-34615f1972b1
-- title:
--   Aug Core: stable inf
-- statement:
--   The Aug Core construction uses the stable inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L68-L70

import Mathlib
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationSpanEqIdOnIrreducibleStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ] {m : ℕ}

theorem GlobalTheory.AugCore.stable_inf (S : Γ →* Matrix (Fin m) (Fin m) K) {L P : Submodule K (Fin m → K)}
    (hL : Stable S L) (hP : Stable S P) : Stable S (L ⊓ P) := by sorry
