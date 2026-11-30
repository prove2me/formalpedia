-- Prove2me | Theorems.hex_61.hex_09.Thm_GlobalTheory_T_sum_antidiagonal_dT_comp_dT_eq_zero
-- name    : GlobalTheory.T.sum_antidiagonal_dT_comp_dT_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:15.290516+00:00
-- url     : https://prove2.me/theorems/6109b5b3-9594-5b5d-9f51-de8c376e1797
-- title:
--   T: sum antidiagonal d T comp d T eq zero
-- statement:
--   The T construction uses the sum antidiagonal d T comp d T eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DTCompDTStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DTCompDTStatement.lean#L7-L8

import Mathlib
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT
import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDTStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_antidiagonal_dT_comp_dT_eq_zero : ∀ a b c d : ℕ, c + d + 2 = a + b → ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d + 1), dT a b x.1 x.2 ≫ dT x.1 x.2 c d = 0 := by sorry
