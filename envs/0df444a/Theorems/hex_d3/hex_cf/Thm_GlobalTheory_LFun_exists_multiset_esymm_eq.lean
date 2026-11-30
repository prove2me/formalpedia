-- Prove2me | Theorems.hex_d3.hex_cf.Thm_GlobalTheory_LFun_exists_multiset_esymm_eq
-- name    : GlobalTheory.LFun.exists_multiset_esymm_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:20:18.76233+00:00
-- url     : https://prove2.me/theorems/d3cfd3b6-f9de-5b90-b63b-5f94d21d9e8b
-- title:
--   LFun: exists multiset esymm eq
-- statement:
--   The LFun construction uses the exists multiset esymm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMultisetSatakeEigenvalueEq.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMultisetSatakeEigenvalueEq.lean#L10-L26

import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_a3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEq
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun
open Polynomial

theorem GlobalTheory.LFun.exists_multiset_esymm_eq (n : ℕ) (e : ℕ → ℂ) (h0 : e 0 = 1) (hn : e n ≠ 0) :
    ∃ A : Multiset ℂ, A.card = n ∧ (0 : ℂ) ∉ A ∧ ∀ j ≤ n, A.esymm j = e j := by sorry
