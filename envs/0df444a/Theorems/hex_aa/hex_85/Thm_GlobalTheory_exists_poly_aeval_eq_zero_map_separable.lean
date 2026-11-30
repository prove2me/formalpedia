-- Prove2me | Theorems.hex_aa.hex_85.Thm_GlobalTheory_exists_poly_aeval_eq_zero_map_separable
-- name    : GlobalTheory.exists_poly_aeval_eq_zero_map_separable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:51.383325+00:00
-- url     : https://prove2.me/theorems/aa85ad50-b542-406e-a26d-94bd93352a4e
-- title:
--   Global Theory: exists poly aeval eq zero map separable
-- statement:
--   The Global Theory construction uses the exists poly aeval eq zero map separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableAnnihilatingPoly.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableAnnihilatingPoly.lean#L7-L33

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_b9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableAnnihilatingPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.exists_poly_aeval_eq_zero_map_separable :
    ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [CharZero C] (φ : ℤ_[p] →+* C) (Λ : Type)
      [CommRing Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ]
      [FaithfulSMul ℤ_[p] Λ] (a : Λ),
      ∃ f : Polynomial ℤ_[p], Polynomial.aeval a f = 0 ∧ (f.map φ).Separable := by sorry
