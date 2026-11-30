-- Prove2me | Theorems.hex_75.hex_63.Thm_GlobalTheory_T_derivationOn_vanishing_on_subalgebra_killed_sq
-- name    : GlobalTheory.T.derivationOn_vanishing_on_subalgebra_killed_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:23.146963+00:00
-- url     : https://prove2.me/theorems/7563fdfc-f665-405c-ae48-18fe7b5ab37d
-- title:
--   T: derivation On vanishing on subalgebra killed sq
-- statement:
--   The T construction uses the derivation On vanishing on subalgebra killed sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnVanishingOnSubalgebraKilledSqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnVanishingOnSubalgebraKilledSqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSq
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_87.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivationOn_vanishing_on_subalgebra_killed_sq : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S), IsTrData B C tr a b e → ∀ D : S → M, IsDerOn C D → (∀ β ∈ B, D β = 0) → ∀ x ∈ C, (e * e) • D x = 0 := by sorry
