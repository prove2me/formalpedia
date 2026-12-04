-- Prove2me | Theorems.hex_b9.hex_e0.Thm_GlobalTheory_valuation_pow_sub_pow_lt_one
-- name    : GlobalTheory.valuation_pow_sub_pow_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:49.225448+00:00
-- url     : https://prove2.me/theorems/b9e08052-d3de-51f1-b0be-df5a4733e358
-- title:
--   Global Theory: valuation pow sub pow lt one
-- statement:
--   The Global Theory construction uses the valuation pow sub pow lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowApplySubPowLtOne.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowApplySubPowLtOne.lean#L8-L17

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_97.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory

theorem GlobalTheory.valuation_pow_sub_pow_lt_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {a b : Ω}
    (ha : A.valuation a ≤ 1) (hb : A.valuation b ≤ 1) (hab : A.valuation (a - b) < 1) (k : ℕ) :
    A.valuation (a ^ k - b ^ k) < 1 := by sorry
