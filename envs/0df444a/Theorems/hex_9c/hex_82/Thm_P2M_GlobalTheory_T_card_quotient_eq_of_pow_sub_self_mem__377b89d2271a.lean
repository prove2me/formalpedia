-- Prove2me | Theorems.hex_9c.hex_82.Thm_P2M_GlobalTheory_T_card_quotient_eq_of_pow_sub_self_mem__377b89d2271a
-- name    : P2M_GlobalTheory_T_card_quotient_eq_of_pow_sub_self_mem__377b89d2271a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:48.088051+00:00
-- url     : https://prove2.me/theorems/9c82614d-a893-4ec3-950c-a97b248ff591
-- title:
--   P2 M Global Theory T card quotient eq of pow sub self mem  377b89d2271a: P2 M Global Theory T card quotient eq of pow sub self mem  377b89d2271a
-- statement:
--   The P2 M Global Theory T card quotient eq of pow sub self mem  377b89d2271a construction uses the P2 M Global Theory T card quotient eq of pow sub self mem  377b89d2271a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardQuotientEqOfPowSubSelfMemStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardQuotientEqOfPowSubSelfMemStatement.lean#L6-L8

import Mathlib
import Definitions.hex_8d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMem
import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_card_quotient_eq_of_pow_sub_self_mem__377b89d2271a : ∀ {R : Type} [CommRing R] (P : Ideal R) [P.IsMaximal] (q : ℕ) (ζ : R), 2 ≤ q → ζ ^ (q - 1) = 1 →
    (∀ j : ℕ, 0 < j → j < q - 1 → ζ ^ j - 1 ∉ P) → (∀ y : R, y ^ q - y ∈ P) → Nat.card (R ⧸ P) = q := by sorry

alias «GlobalTheory».«T».«card_quotient_eq_of_pow_sub_self_mem'» := P2M_GlobalTheory_T_card_quotient_eq_of_pow_sub_self_mem__377b89d2271a
