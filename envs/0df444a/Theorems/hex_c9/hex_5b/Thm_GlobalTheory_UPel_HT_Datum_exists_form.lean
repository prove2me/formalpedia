-- Prove2me | Theorems.hex_c9.hex_5b.Thm_GlobalTheory_UPel_HT_Datum_exists_form
-- name    : GlobalTheory.UPel.HT.Datum.exists_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:04:11.723391+00:00
-- url     : https://prove2.me/theorems/c95b7630-ff1c-5aa6-9769-8c206ff6b06d
-- title:
--   Datum: exists form
-- statement:
--   The Datum construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L146-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L146-L162

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Datum.exists_form (D : Datum p) : ∃ φ : D.VQ → D.VQ → ℝ,
  (∀ u, u ≠ 0 → 0 < φ u u) ∧
  (∀ (x : D.O) (u w : D.VQ), φ (D.actQ x u) w = φ u (D.actQ (D.star x).unop w)) ∧
  (∀ (q : ℚ) (u w : D.VQ), φ (q • u) w = q * φ u w) ∧
  (∀ (q : ℚ) (u w : D.VQ), φ u (q • w) = q * φ u w) := by sorry
