-- Prove2me | Theorems.hex_b4.hex_3e.Thm_GlobalTheory_T_exists_multiset_satakeEigenvalue_eq
-- name    : GlobalTheory.T.exists_multiset_satakeEigenvalue_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:24:31.080898+00:00
-- url     : https://prove2.me/theorems/b43e76be-5ae7-553b-98de-90e1c1d3a8e4
-- title:
--   T: exists multiset satake Eigenvalue eq
-- statement:
--   The T construction uses the exists multiset satake Eigenvalue eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMultisetSatakeEigenvalueEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMultisetSatakeEigenvalueEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEq
import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEqStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_multiset_satakeEigenvalue_eq : ∀ (q n : ℕ), q ≠ 0 → ∀ c : ℕ → ℂ, c 0 = 1 → c n ≠ 0 → ∃ B : Multiset ℂˣ, B.card = n ∧ ∀ j ≤ n, satEig q n B j = c j := by sorry
