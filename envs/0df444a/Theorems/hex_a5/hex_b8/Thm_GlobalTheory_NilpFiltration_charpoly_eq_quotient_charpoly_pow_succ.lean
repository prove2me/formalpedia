-- Prove2me | Theorems.hex_a5.hex_b8.Thm_GlobalTheory_NilpFiltration_charpoly_eq_quotient_charpoly_pow_succ
-- name    : GlobalTheory.NilpFiltration.charpoly_eq_quotient_charpoly_pow_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:34:13.313151+00:00
-- url     : https://prove2.me/theorems/a5b8563b-6e71-55ee-9d5d-5a6690bb0cfc
-- title:
--   Nilp Filtration: charpoly eq quotient charpoly pow succ
-- statement:
--   The Nilp Filtration construction uses the charpoly eq quotient charpoly pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqQuotientCharpolyPow.lean#L19-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqQuotientCharpolyPow.lean#L19-L109

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory GlobalTheory.NilpFiltration

theorem GlobalTheory.NilpFiltration.charpoly_eq_quotient_charpoly_pow_succ (K : Type) [Field K] : ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (t T : Module.End K X) (_ : Commute t T) (_ : t ^ (n + 1) = 0)
    (_ : ∀ x, t x = 0 → x ∈ LinearMap.range (t ^ n))
    (hT : LinearMap.range t ≤ (LinearMap.range t).comap T),
    LinearMap.charpoly T =
      (LinearMap.charpoly ((LinearMap.range t).mapQ (LinearMap.range t) T hT)) ^ (n + 1) := by sorry
