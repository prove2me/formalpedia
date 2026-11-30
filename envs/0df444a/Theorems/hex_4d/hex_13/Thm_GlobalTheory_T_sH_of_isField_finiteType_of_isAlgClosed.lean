-- Prove2me | Theorems.hex_4d.hex_13.Thm_GlobalTheory_T_sH_of_isField_finiteType_of_isAlgClosed
-- name    : GlobalTheory.T.sH_of_isField_finiteType_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:13.560709+00:00
-- url     : https://prove2.me/theorems/4d13d78d-1437-59f8-b95c-f260b78c1e4a
-- title:
--   T: s H of is Field finite Type of is Alg Closed
-- statement:
--   The T construction uses the s H of is Field finite Type of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFieldStrictlyHenselianStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFieldStrictlyHenselianStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFieldStrictlyHenselian
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFieldStrictlyHenselianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sH_of_isField_finiteType_of_isAlgClosed : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B], IsField B → SH B := by sorry
