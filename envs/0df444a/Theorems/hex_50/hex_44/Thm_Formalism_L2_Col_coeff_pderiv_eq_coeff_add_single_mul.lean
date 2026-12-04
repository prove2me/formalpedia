-- Prove2me | Theorems.hex_50.hex_44.Thm_Formalism_L2_Col_coeff_pderiv_eq_coeff_add_single_mul
-- name    : Formalism.L2.Col.coeff_pderiv_eq_coeff_add_single_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:00:07.10756+00:00
-- url     : https://prove2.me/theorems/5044c37a-14ac-5cf0-a271-bffab337be46
-- title:
--   Col: coeff pderiv eq coeff add single mul
-- statement:
--   The Col construction uses the coeff pderiv eq coeff add single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L85-L91

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {σ : Type}
variable [DecidableEq σ]

theorem Formalism.L2.Col.coeff_pderiv_eq_coeff_add_single_mul (v : σ) (F : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    coeff m (pderiv v F) = coeff (m + Finsupp.single v 1) F * ((m v : ℂ) + 1) := by sorry
