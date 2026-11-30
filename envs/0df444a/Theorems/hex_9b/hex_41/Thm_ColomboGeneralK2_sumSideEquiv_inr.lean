-- Prove2me | Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
-- name    : ColomboGeneralK2.sumSideEquiv_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:37.603442+00:00
-- url     : https://prove2.me/theorems/9b41ed1b-35e1-5639-bfbe-f0a476b0cfb3
-- title:
--   Colombo General K2: sum Side Equiv inr
-- statement:
--   The Colombo General K2 construction uses the sum Side Equiv inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L50-L52
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L50-L52

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.sumSideEquiv_inr (m : Nat) (q : Fin m) :
    sumSideEquiv m (Sum.inr q) = (q, 1) := by sorry

attribute [defeq] ColomboGeneralK2.sumSideEquiv_inr
