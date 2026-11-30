-- Prove2me | Theorems.hex_ce.hex_be.Thm_GlobalTheory_BandLemmaFirst_main
-- name    : GlobalTheory.BandLemmaFirst.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:56:37.678711+00:00
-- url     : https://prove2.me/theorems/cebe71aa-5123-51c2-8e51-a6f10652ed08
-- title:
--   Band Lemma First: main
-- statement:
--   The Band Lemma First construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherBis.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherBis.lean#L7-L15

import Mathlib
import Definitions.hex_a3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.BandLemmaFirst

theorem GlobalTheory.BandLemmaFirst.main :
    (let d1 : {k : Type u_1} → [Field k] → {ι : Type u_2} → (ι → ℕ) → ℕ → Matrix ι ι k → Prop :=
      @(fun {k : Type u_1} [Field k] {ι : Type u_2} (ℓ : ι → ℕ) (j : ℕ) (X : Matrix ι ι k) ↦
        ∀ (r s : ι), ℓ s < ℓ r + j → X r s = (0 : k));
    ∀ {k : Type u_1} [inst : Field k] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {ℓ : ι → ℕ} {j : ℕ}
      {X Y : Matrix ι ι k}, d1 ℓ j X → d1 ℓ j Y → d1 ℓ j (X + Y)) := by sorry
