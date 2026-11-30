-- Prove2me | Theorems.hex_98.hex_e6.Thm_P2M_GlobalTheory_BK_DivApprox_norm_coeff_mul_le__3bccf9cc4e1d
-- name    : P2M_GlobalTheory_BK_DivApprox_norm_coeff_mul_le__3bccf9cc4e1d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:09.632907+00:00
-- url     : https://prove2.me/theorems/98e60610-299f-40c8-8adc-a39fab929b35
-- title:
--   P2 M Global Theory BK Div Approx norm coeff mul le  3bccf9cc4e1d: P2 M Global Theory BK Div Approx norm coeff mul le  3bccf9cc4e1d
-- statement:
--   The P2 M Global Theory BK Div Approx norm coeff mul le  3bccf9cc4e1d construction uses the P2 M Global Theory BK Div Approx norm coeff mul le  3bccf9cc4e1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralPowerSeriesDivisionApprox.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralPowerSeriesDivisionApprox.lean#L10-L14

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_81.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralPowerSeriesDivisionApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.DivApprox
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem P2M_GlobalTheory_BK_DivApprox_norm_coeff_mul_le__3bccf9cc4e1d {f g : K⟦X⟧} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n, ‖coeff n f‖ ≤ a) (hg : ∀ n, ‖coeff n g‖ ≤ b) (n : ℕ) :
    ‖coeff n (f * g)‖ ≤ a * b := by sorry

alias «GlobalTheory».«BK».«DivApprox».«norm_coeff_mul_le'» := P2M_GlobalTheory_BK_DivApprox_norm_coeff_mul_le__3bccf9cc4e1d
