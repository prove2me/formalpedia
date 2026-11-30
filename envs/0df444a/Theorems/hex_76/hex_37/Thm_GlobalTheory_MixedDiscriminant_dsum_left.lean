-- Prove2me | Theorems.hex_76.hex_37.Thm_GlobalTheory_MixedDiscriminant_dsum_left
-- name    : GlobalTheory.MixedDiscriminant.dsum_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:17.462516+00:00
-- url     : https://prove2.me/theorems/76373941-ee64-44c4-b23f-bbebe2352248
-- title:
--   Mixed Discriminant: dsum left
-- statement:
--   The Mixed Discriminant construction uses the dsum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L56-L77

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

theorem GlobalTheory.MixedDiscriminant.dsum_left {J : Type} [Fintype J] (π : J → Equiv.Perm (Fin n))
    (c d : J → Fin n → Fin n → Fin n → ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ j k i b, c j k i b = ∑ a, Q a i * d j k a b) : dsum π c = Q.det * dsum π d := by sorry
