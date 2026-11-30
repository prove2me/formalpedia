-- Prove2me | Theorems.hex_63.hex_2b.Thm_GlobalTheory_T_exists_separable_annihilating_poly
-- name    : GlobalTheory.T.exists_separable_annihilating_poly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:31.344977+00:00
-- url     : https://prove2.me/theorems/632b6f1d-4751-47c1-a083-2fd2429b043d
-- title:
--   T: exists separable annihilating poly
-- statement:
--   The T construction uses the exists separable annihilating poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableAnnihilatingPolyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableAnnihilatingPolyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableAnnihilatingPoly
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_fa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableAnnihilatingPolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_separable_annihilating_poly : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [CharZero C] (φ : ℤ_[p] →+* C) (Λ : Type) [CommRing Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (a : Λ), ∃ f : Polynomial ℤ_[p], Polynomial.aeval a f = 0 ∧ (f.map φ).Separable := by sorry
