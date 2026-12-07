-- Prove2me | Theorems.hex_c3.hex_5b.Thm_GlobalTheory_BKReal_coeff_iterate_derivative_descFactorial
-- name    : GlobalTheory.BKReal.coeff_iterate_derivative_descFactorial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:28.188482+00:00
-- url     : https://prove2.me/theorems/c35b2cc5-897d-5993-9194-60fec890af80
-- title:
--   BKReal: coeff iterate derivative desc Factorial
-- statement:
--   The BKReal construction uses the coeff iterate derivative desc Factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivative.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivative.lean#L7-L15

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open GlobalTheory GlobalTheory.BKReal

theorem GlobalTheory.BKReal.coeff_iterate_derivative_descFactorial (K : Type) [NormedField K] (p : ℕ) (f : K⟦X⟧) (m : ℕ) :
    coeff m ((⇑(derivative K))^[p] f) = ((m + p).descFactorial p : K) * coeff (m + p) f := by sorry
