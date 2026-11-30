-- Prove2me | Theorems.hex_6f.hex_05.Thm_GlobalTheory_LieFaithful_map_sub_two_pow_mul_mem
-- name    : GlobalTheory.LieFaithful.map_sub_two_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:49.188142+00:00
-- url     : https://prove2.me/theorems/6f05acab-66f5-4f72-8fec-37ee48d922ec
-- title:
--   Lie Faithful: map sub two pow mul mem
-- statement:
--   The Lie Faithful construction uses the map sub two pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L11-L42

import Mathlib
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing

theorem GlobalTheory.LieFaithful.map_sub_two_pow_mul_mem {R : Type} [CommRing R] (m : Ideal R) (φ : R →+* R)
    (h : ∀ x ∈ m, φ x - 2 * x ∈ m ^ 2) (n : ℕ) :
    ∀ y ∈ m ^ (n + 1), φ y - 2 ^ (n + 1) * y ∈ m ^ (n + 2) := by sorry
