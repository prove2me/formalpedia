-- Prove2me | Theorems.hex_4b.hex_d9.Thm_GlobalTheory_T_fixed_units_finitely_many_norms
-- name    : GlobalTheory.T.fixed_units_finitely_many_norms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:21:59.111845+00:00
-- url     : https://prove2.me/theorems/4bd927c0-2eab-41df-9b04-277aea83b954
-- title:
--   T: fixed units finitely many norms
-- statement:
--   The T construction uses the fixed units finitely many norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedUnitsFinitelyManyNormsStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedUnitsFinitelyManyNormsStatement.lean#L5-L8

import Mathlib
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Mathlib
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_units_finitely_many_norms : ∀ (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L), (∀ x, c (c x) = x) →
    ∃ S : Finset L, ∀ ε : Lˣ, IsIntegral ℤ (ε : L) → IsIntegral ℤ ((ε⁻¹ : Lˣ) : L) → c ε = ε →
      ∃ f ∈ S, ∃ η : Lˣ, IsIntegral ℤ (η : L) ∧ IsIntegral ℤ ((η⁻¹ : Lˣ) : L) ∧ (ε : L) = f * ((η : L) * c η) := by sorry
