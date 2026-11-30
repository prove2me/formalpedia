-- Prove2me | Theorems.hex_d2.hex_cc.Thm_GlobalTheory_MixedDiscriminant_alt_sum_change
-- name    : GlobalTheory.MixedDiscriminant.alt_sum_change
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:27:41.148441+00:00
-- url     : https://prove2.me/theorems/d2cc77bd-8c5f-4994-97aa-3a98bce553ed
-- title:
--   Mixed Discriminant: alt sum change
-- statement:
--   The Mixed Discriminant construction uses the alt sum change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L19-L26

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}

theorem GlobalTheory.MixedDiscriminant.alt_sum_change (N R Q : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n))
    (h : ∀ i k, N i k = ∑ a, Q a i * R a k) :
    ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, N (t (p k)) k =
      Q.det * ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, R (t (p k)) k := by sorry
