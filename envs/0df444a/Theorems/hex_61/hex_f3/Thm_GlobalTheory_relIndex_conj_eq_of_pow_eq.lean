-- Prove2me | Theorems.hex_61.hex_f3.Thm_GlobalTheory_relIndex_conj_eq_of_pow_eq
-- name    : GlobalTheory.relIndex_conj_eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:36:38.717926+00:00
-- url     : https://prove2.me/theorems/61f3d6e8-4777-5a75-997f-57a4dc7999bd
-- title:
--   Global Theory: rel Index conj eq of pow eq
-- statement:
--   The Global Theory construction uses the rel Index conj eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjEqOfPowEq.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjEqOfPowEq.lean#L104-L115

import Mathlib
import Definitions.hex_9f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Subgroup

theorem GlobalTheory.relIndex_conj_eq_of_pow_eq : ∀ (A : Type) [Group A] (K : Subgroup A) (g : A) (n : ℕ), 0 < n →
    (K.map (MulAut.conj g).toMonoidHom).relIndex K ≠ 0 →
    K.relIndex (K.map (MulAut.conj g).toMonoidHom) ≠ 0 →
    (K.map (MulAut.conj (g ^ n)).toMonoidHom).relIndex K =
      K.relIndex (K.map (MulAut.conj (g ^ n)).toMonoidHom) →
    (K.map (MulAut.conj g).toMonoidHom).relIndex K =
      K.relIndex (K.map (MulAut.conj g).toMonoidHom) := by sorry
