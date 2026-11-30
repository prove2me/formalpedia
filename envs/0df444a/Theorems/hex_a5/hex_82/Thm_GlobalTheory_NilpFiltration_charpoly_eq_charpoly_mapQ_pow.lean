-- Prove2me | Theorems.hex_a5.hex_82.Thm_GlobalTheory_NilpFiltration_charpoly_eq_charpoly_mapQ_pow
-- name    : GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:35.530134+00:00
-- url     : https://prove2.me/theorems/a5825cde-59c9-58fe-9165-0a00088c87d6
-- title:
--   Nilp Filtration: charpoly eq charpoly map Q pow
-- statement:
--   The Nilp Filtration construction uses the charpoly eq charpoly map Q pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqQuotientCharpolyPow.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqQuotientCharpolyPow.lean#L111-L119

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

theorem GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow : ∀ (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module K X]
    [FiniteDimensional K X]
    (t T : Module.End K X) (_ : Commute t T) (e : ℕ) (_ : 0 < e) (_ : t ^ e = 0)
    (_ : ∀ x, t x = 0 → x ∈ LinearMap.range (t ^ (e - 1)))
    (hT : LinearMap.range t ≤ (LinearMap.range t).comap T),
    LinearMap.charpoly T = (LinearMap.charpoly ((LinearMap.range t).mapQ (LinearMap.range t) T hT)) ^ e := by sorry
