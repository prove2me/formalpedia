-- Prove2me | Theorems.hex_57.hex_1f.Thm_GlobalTheory_T_exists_isAlgebraic_ratFunc_fractionRing_dedekind
-- name    : GlobalTheory.T.exists_isAlgebraic_ratFunc_fractionRing_dedekind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:30.046385+00:00
-- url     : https://prove2.me/theorems/571fff1e-ff66-4642-a68c-8addaaab381c
-- title:
--   T: exists is Algebraic rat Func fraction Ring dedekind
-- statement:
--   The T construction uses the exists is Algebraic rat Func fraction Ring dedekind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekindStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekindStatement.lean#L5-L6

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Mathlib
import Definitions.hex_4e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekindStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isAlgebraic_ratFunc_fractionRing_dedekind : ∀ (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B → ∃ _ : Algebra (RatFunc k) (FractionRing B), Algebra.IsAlgebraic (RatFunc k) (FractionRing B) := by sorry
