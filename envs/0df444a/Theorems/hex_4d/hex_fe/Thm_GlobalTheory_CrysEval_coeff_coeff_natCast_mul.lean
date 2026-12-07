-- Prove2me | Theorems.hex_4d.hex_fe.Thm_GlobalTheory_CrysEval_coeff_coeff_natCast_mul
-- name    : GlobalTheory.CrysEval.coeff_coeff_natCast_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:08.334605+00:00
-- url     : https://prove2.me/theorems/4dfe3f50-a174-5108-9b45-07058d8ddf57
-- title:
--   Crys Eval: coeff coeff nat Cast mul
-- statement:
--   The Crys Eval construction uses the coeff coeff nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPolynomialApproxDividedTwoVariableSet.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPolynomialApproxDividedTwoVariableSet.lean#L9-L11

import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_e2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPolynomialApproxDividedTwoVariableSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism GlobalTheory.CrysEval
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysEval

theorem GlobalTheory.CrysEval.coeff_coeff_natCast_mul {K : Type} [CommRing K] (m : ℕ) (q : K⟦X⟧⟦X⟧) (i n : ℕ) :
    coeff n (coeff i ((m : K⟦X⟧⟦X⟧) * q)) = (m : K) * coeff n (coeff i q) := by sorry
