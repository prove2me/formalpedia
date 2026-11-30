-- Prove2me | Theorems.hex_ca.hex_8a.Thm_GlobalTheory_UPel_HT_exists_datum_a_one
-- name    : GlobalTheory.UPel.HT.exists_datum_a_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:26.150482+00:00
-- url     : https://prove2.me/theorems/ca8a4092-ead3-551f-a534-8f9e5f190a7a
-- title:
--   HT: exists datum a one
-- statement:
--   The HT construction uses the exists datum a one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumAOne.lean#L257-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumAOne.lean#L257-L258

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBotOfIsIntegral
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumAOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct ComplexConjugate
open GlobalTheory.Published.LandherrModel GlobalTheory.UPel.HT.Gauss
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open GaussOne

theorem GlobalTheory.UPel.HT.exists_datum_a_one : ∃ (_ : Fact (Nat.Prime 5)) (D : Datum 5), D.a = 1 ∧ D.n = 1 ∧ D.m = 1 := by sorry
