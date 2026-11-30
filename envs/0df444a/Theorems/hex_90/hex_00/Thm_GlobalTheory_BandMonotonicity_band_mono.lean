-- Prove2me | Theorems.hex_90.hex_00.Thm_GlobalTheory_BandMonotonicity_band_mono
-- name    : GlobalTheory.BandMonotonicity.band_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:56:31.707564+00:00
-- url     : https://prove2.me/theorems/9000f996-3a5d-520f-8ee6-e605324c3307
-- title:
--   Band Monotonicity: band mono
-- statement:
--   The Band Monotonicity construction uses the band mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BandMono.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BandMono.lean#L7-L14

import Mathlib
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BandMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.BandMonotonicity

theorem GlobalTheory.BandMonotonicity.band_mono :
    (let d1 : {k : Type u_1} → [Field k] → {ι : Type u_2} → (ι → ℕ) → ℕ → Matrix ι ι k → Prop :=
      @(fun {k : Type u_1} [Field k] {ι : Type u_2} (ℓ : ι → ℕ) (j : ℕ) (X : Matrix ι ι k) ↦
        ∀ (r s : ι), ℓ s < ℓ r + j → X r s = (0 : k));
    ∀ {k : Type u_1} [inst : Field k] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {ℓ : ι → ℕ}
      {i j : ℕ} {X : Matrix ι ι k}, d1 ℓ j X → i ≤ j → d1 ℓ i X) := by sorry
