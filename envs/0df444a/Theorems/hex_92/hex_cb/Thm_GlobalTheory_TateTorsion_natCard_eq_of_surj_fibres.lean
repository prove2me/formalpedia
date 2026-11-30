-- Prove2me | Theorems.hex_92.hex_cb.Thm_GlobalTheory_TateTorsion_natCard_eq_of_surj_fibres
-- name    : GlobalTheory.TateTorsion.natCard_eq_of_surj_fibres
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:41.971464+00:00
-- url     : https://prove2.me/theorems/92cbb434-de5d-54dc-9a88-ab0b4e7a8702
-- title:
--   Tate Torsion: nat Card eq of surj fibres
-- statement:
--   The Tate Torsion construction uses the nat Card eq of surj fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitude.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitude.lean#L7-L22

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_fe.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLTorsionEqPowOfTateSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory GlobalTheory.TateTorsion

theorem GlobalTheory.TateTorsion.natCard_eq_of_surj_fibres {α β γ : Type*} (g : α → β) (f : α → γ)
    (hg : Function.Surjective g) (hf : Function.Surjective f)
    (h : ∀ x y, g x = g y ↔ f x = f y) : Nat.card β = Nat.card γ := by sorry
