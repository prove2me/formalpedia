-- Prove2me | Theorems.hex_84.hex_68.Thm_GlobalTheory_T_pic_divisible_dedekind_finiteType_algClosed
-- name    : GlobalTheory.T.pic_divisible_dedekind_finiteType_algClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:04:07.739455+00:00
-- url     : https://prove2.me/theorems/8468286b-72e8-4763-9a51-c41681dcff50
-- title:
--   T: pic divisible dedekind finite Type alg Closed
-- statement:
--   The T construction uses the pic divisible dedekind finite Type alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicDivisibleDedekindFiniteTypeAlgClosedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicDivisibleDedekindFiniteTypeAlgClosedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Mathlib
import Definitions.hex_92.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pic_divisible_dedekind_finiteType_algClosed : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ c : CommRing.Pic B, ∃ d, d ^ q = c := by sorry
