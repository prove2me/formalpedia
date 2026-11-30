-- Prove2me | Theorems.hex_98.hex_00.Thm_GlobalTheory_MixedDiscriminant_eq_sum_single
-- name    : GlobalTheory.MixedDiscriminant.eq_sum_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:28:02.358642+00:00
-- url     : https://prove2.me/theorems/9800b9c0-3243-4935-b411-03d390ffa33f
-- title:
--   Mixed Discriminant: eq sum single
-- statement:
--   The Mixed Discriminant construction uses the eq sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L28-L29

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

theorem GlobalTheory.MixedDiscriminant.eq_sum_single (v : Fin n → ℂ) : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by sorry
