-- Prove2me | Theorems.hex_b1.hex_96.Thm_GlobalTheory_Proof_sandwich_datum_actions_ring_homs_actions_ringHom
-- name    : GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:50.45117+00:00
-- url     : https://prove2.me/theorems/b196ec18-a285-50f5-8ffc-a04f2b5845e3
-- title:
--   sandwich datum actions ring homs: actions ring Hom
-- statement:
--   The sandwich datum actions ring homs construction uses the actions ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SandwichDatumActionsRingHoms.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SandwichDatumActionsRingHoms.lean#L7-L10

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_46.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumActionsRingHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.sandwich_datum_actions_ring_homs

theorem GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ), (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actT D) ∧ (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actH D) := by sorry
