-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_T_coeff_coeff_pow_eq_of_coeff_coeff_eq_le
-- name    : GlobalTheory.T.coeff_coeff_pow_eq_of_coeff_coeff_eq_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:22:30.302246+00:00
-- url     : https://prove2.me/theorems/68f0bcbf-b5ac-5547-a1f7-08ca841cba60
-- title:
--   T: coeff coeff pow eq of coeff coeff eq le
-- statement:
--   The T construction uses the coeff coeff pow eq of coeff coeff eq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffCoeffPowEqOfBoxStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffCoeffPowEqOfBoxStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBox
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_c6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBoxStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_coeff_pow_eq_of_coeff_coeff_eq_le : ∀ (R : Type) [CommRing R] (m i n : ℕ) (G H : R⟦X⟧⟦X⟧), (∀ i' ≤ i, ∀ n' ≤ n, coeff n' (coeff i' G) = coeff n' (coeff i' H)) → coeff n (coeff i (G ^ m)) = coeff n (coeff i (H ^ m)) := by sorry
