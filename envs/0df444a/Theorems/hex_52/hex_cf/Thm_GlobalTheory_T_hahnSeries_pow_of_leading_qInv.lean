-- Prove2me | Theorems.hex_52.hex_cf.Thm_GlobalTheory_T_hahnSeries_pow_of_leading_qInv
-- name    : GlobalTheory.T.hahnSeries_pow_of_leading_qInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:10.598246+00:00
-- url     : https://prove2.me/theorems/52cfe161-80d8-4d92-b6d8-daffb4fce3f2
-- title:
--   T: hahn Series pow of leading q Inv
-- statement:
--   The T construction uses the hahn Series pow of leading q Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesPowOfLeadingQInvStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesPowOfLeadingQInvStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInv
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hahnSeries_pow_of_leading_qInv : ∀ {R : Type} [CommRing R] (x : HahnSeries ℚ R), x.coeff (-1) = 1 → (∀ r : ℚ, r < -1 → x.coeff r = 0) → ∀ m : ℕ, (x ^ m).coeff (-(m : ℚ)) = 1 ∧ ∀ r : ℚ, r < -(m : ℚ) → (x ^ m).coeff r = 0 := by sorry
