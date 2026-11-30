-- Prove2me | Theorems.hex_66.hex_e6.Thm_GlobalTheory_BadCount_Inh_exists_whit_half
-- name    : GlobalTheory.BadCount.Inh.exists_whit_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:37.387898+00:00
-- url     : https://prove2.me/theorems/66e6a637-e58b-5d82-9bbd-d9cd8f7f015e
-- title:
--   Inh: exists whit half
-- statement:
--   The Inh construction uses the exists whit half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerDatumAndHalfLevels.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerDatumAndHalfLevels.lean#L120-L122

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.Inh
variable {A : Type} [CommRing A] {n : ℕ}
variable (D : D7)

theorem GlobalTheory.BadCount.Inh.exists_whit_half : ∀ (D : D7) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ),
    (∀ kv, ψ kv ≠ 1) → (∃ (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ), IsWhit D P lam ψ) ∧ ∀ k, ∃ H, IsHalf D k H := by sorry
