-- Prove2me | Theorems.hex_4c.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_dualNorm_pointOf_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.dualNorm_pointOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:13.619264+00:00
-- url     : https://prove2.me/theorems/4cbc88b0-9c16-52f0-86ec-c884b4f96e41
-- title:
--   Crofton: dual Norm point Of eq
-- statement:
--   The Crofton construction uses the dual Norm point Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L31-L35

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_ae.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LogGapMeasurableScaleStable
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
noncomputable section
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.dualNorm_pointOf_eq (h : HermNorm n) (y : EuclideanSpace ℂ (Fin n)) :
    h.dualNorm (h.pointOf y) = ‖y‖ := by sorry
