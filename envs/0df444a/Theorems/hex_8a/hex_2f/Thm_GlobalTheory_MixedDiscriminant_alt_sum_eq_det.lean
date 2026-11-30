-- Prove2me | Theorems.hex_8a.hex_2f.Thm_GlobalTheory_MixedDiscriminant_alt_sum_eq_det
-- name    : GlobalTheory.MixedDiscriminant.alt_sum_eq_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:03.56391+00:00
-- url     : https://prove2.me/theorems/8a2f26f4-7b47-58d9-8864-2cb6a7039640
-- title:
--   Mixed Discriminant: alt sum eq det
-- statement:
--   The Mixed Discriminant construction uses the alt sum eq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L11-L17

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

theorem GlobalTheory.MixedDiscriminant.alt_sum_eq_det (N : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n)) :
    ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, N (t (p k)) k =
      (N.submatrix id p.symm).det := by sorry
