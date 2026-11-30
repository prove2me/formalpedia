-- Prove2me | Theorems.hex_bd.hex_66.Thm_GlobalTheory_AlgHomEqEval_algHom_eq_eval
-- name    : GlobalTheory.AlgHomEqEval.algHom_eq_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:07.200291+00:00
-- url     : https://prove2.me/theorems/bd6650b9-5a67-5043-950b-3d1805e1cd14
-- title:
--   Alg Hom Eq Eval: alg Hom eq eval
-- statement:
--   The Alg Hom Eq Eval construction uses the alg Hom eq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AlgHomEqEval.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AlgHomEqEval.lean#L5-L25

import Mathlib
import Definitions.hex_56.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgHomEqEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgHomEqEval

theorem GlobalTheory.AlgHomEqEval.algHom_eq_eval : ∀ {K : Type} [inst : Field K] {P : Type} [Fintype P] [DecidableEq P]
    (θ : (P → K) →ₐ[K] K), ∃ (p : P), ∀ (z : P → K), (θ : (P → K) → K) z = z p := by sorry
