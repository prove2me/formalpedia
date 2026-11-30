-- Prove2me | Theorems.hex_cd.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_PB_abs_coeff_prod_X_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.PB.abs_coeff_prod_X_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:27.724895+00:00
-- url     : https://prove2.me/theorems/cd091b95-a75c-5b02-b330-805634bf018e
-- title:
--   PB: abs coeff prod X le one
-- statement:
--   The PB construction uses the abs coeff prod X le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbsCoeffProdXLeOne.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbsCoeffProdXLeOne.lean#L9-L16

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_64.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbsCoeffProdXLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.abs_coeff_prod_X_le_one {σ : Type} {n : ℕ} (w : Fin n → σ) (m : σ →₀ ℕ) :
    |coeff m (∏ j, X (w j) : MvPolynomial σ ℝ)| ≤ 1 := by sorry
