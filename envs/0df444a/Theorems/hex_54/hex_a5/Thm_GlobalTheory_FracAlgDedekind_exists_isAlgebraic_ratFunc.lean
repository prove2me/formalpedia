-- Prove2me | Theorems.hex_54.hex_a5.Thm_GlobalTheory_FracAlgDedekind_exists_isAlgebraic_ratFunc
-- name    : GlobalTheory.FracAlgDedekind.exists_isAlgebraic_ratFunc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:03.727808+00:00
-- url     : https://prove2.me/theorems/54a5407f-1034-5a46-96e6-6e076dd621a5
-- title:
--   Frac Alg Dedekind: exists is Algebraic rat Func
-- statement:
--   The Frac Alg Dedekind construction uses the exists is Algebraic rat Func property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L54-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L54-L72

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FracAlgDedekind
open Order

theorem GlobalTheory.FracAlgDedekind.exists_isAlgebraic_ratFunc : ∀ (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B →
    ∃ _ : Algebra (RatFunc k) (FractionRing B), Algebra.IsAlgebraic (RatFunc k) (FractionRing B) := by sorry
