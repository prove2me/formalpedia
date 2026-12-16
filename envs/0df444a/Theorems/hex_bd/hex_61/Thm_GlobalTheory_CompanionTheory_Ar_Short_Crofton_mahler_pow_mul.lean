-- Prove2me | Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_mahler_pow_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.mahler_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:15.741187+00:00
-- url     : https://prove2.me/theorems/bd61dd03-302d-508c-b5f8-59e2dbc5aba8
-- title:
--   Crofton: mahler pow mul
-- statement:
--   The Crofton construction uses the mahler pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMeasureOfProduct.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMeasureOfProduct.lean#L9-L17

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5b.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.mahler_pow_mul {n e : ℕ} (h : HermNorm n) {q g : MvPolynomial (Fin e × Fin n) ℂ}
    (hq : q ≠ 0) (hg : g ≠ 0) (a : ℕ) :
    mahler h e (q ^ a * g) = (a : ℝ) * mahler h e q + mahler h e g := by sorry
