-- Prove2me | Theorems.hex_a5.hex_7f.Thm_GlobalTheory_InertiaEigenvalues_FrobPow_exists_forall_eq_pow_of_pow_eq_self
-- name    : GlobalTheory.InertiaEigenvalues.FrobPow.exists_forall_eq_pow_of_pow_eq_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:05.824955+00:00
-- url     : https://prove2.me/theorems/a57f75e9-d82c-4632-8ce9-9576696e0997
-- title:
--   Frob Pow: exists forall eq pow of pow eq self
-- statement:
--   The Frob Pow construction uses the exists forall eq pow of pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsForallEqPowOfPowEqSelf.lean#L27-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsForallEqPowOfPowEqSelf.lean#L27-L61

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusPowerEmbeddings
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FrobPow
open Polynomial

theorem GlobalTheory.InertiaEigenvalues.FrobPow.exists_forall_eq_pow_of_pow_eq_self (l : ℕ) [Fact l.Prime] {O k : Type} [CommRing O]
    [IsDomain O] [Field k] [CharP k l] (φ : O →+* k) (τ : O →+* O)
    (hτ : ∀ x, φ x = 0 → φ (τ x) = 0) (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, ∀ x : O, x ^ l ^ n = x → τ x = x ^ l ^ a := by sorry
