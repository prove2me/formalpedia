-- Prove2me | Theorems.hex_a9.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_eq_zero_of_hermNorm_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.eq_zero_of_hermNorm_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:40.64988+00:00
-- url     : https://prove2.me/theorems/a9e429ef-bb90-5d25-bca5-46c2a535fd22
-- title:
--   Crofton: eq zero of herm Norm eq zero
-- statement:
--   The Crofton construction uses the eq zero of herm Norm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AePolynomialNonvanishingRows.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AePolynomialNonvanishingRows.lean#L8-L17

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_dd.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRows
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

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.eq_zero_of_hermNorm_eq_zero {n : ℕ} (h : HermNorm n) {u : Fin n → ℂ} (hu : h.norm u = 0) :
    u = 0 := by sorry
