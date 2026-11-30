-- Prove2me | Theorems.hex_60.hex_aa.Thm_GlobalTheory_card_dual_zmod_le_card
-- name    : GlobalTheory.card_dual_zmod_le_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:20.797513+00:00
-- url     : https://prove2.me/theorems/60aa10b1-c820-48bc-93bb-3b4d21848e34
-- title:
--   Global Theory: card dual zmod le card
-- statement:
--   The Global Theory construction uses the card dual zmod le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardDualZmodLeCard.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardDualZmodLeCard.lean#L8-L25

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_4e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardDualZmodLeCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory

theorem GlobalTheory.card_dual_zmod_le_card :
    ∀ (n : ℕ) [NeZero n] (A : Type) [AddCommGroup A] [Module (ZMod n) A] [Finite A],
      Nat.card (Module.Dual (ZMod n) A) ≤ Nat.card A := by sorry
