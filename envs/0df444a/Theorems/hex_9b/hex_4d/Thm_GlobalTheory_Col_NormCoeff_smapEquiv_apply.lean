-- Prove2me | Theorems.hex_9b.hex_4d.Thm_GlobalTheory_Col_NormCoeff_smapEquiv_apply
-- name    : GlobalTheory.Col.NormCoeff.smapEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:59.489273+00:00
-- url     : https://prove2.me/theorems/9b4df493-8aff-49c4-b01b-63b33a479d90
-- title:
--   Norm Coeff: smap Equiv apply
-- statement:
--   The Norm Coeff construction uses the smap Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapComm.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapComm.lean#L16-L16

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormCoeff
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.NormCoeff.smapEquiv_apply (σ : R ≃+* R) (h : PowerSeries R) : smapEquiv σ h = smap σ h := by sorry
