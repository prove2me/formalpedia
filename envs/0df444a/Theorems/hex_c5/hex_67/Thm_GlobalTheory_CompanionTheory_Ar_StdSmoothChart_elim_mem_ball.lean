-- Prove2me | Theorems.hex_c5.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_elim_mem_ball
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.elim_mem_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:49.499699+00:00
-- url     : https://prove2.me/theorems/c567e7d5-1506-4570-b31c-04d83de8f4cb
-- title:
--   Std Smooth Chart: elim mem ball
-- statement:
--   The Std Smooth Chart construction uses the elim mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L275-L280

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {σ : Type} [Fintype σ] {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.elim_mem_ball (z : Fin g → ℂ) {r : ℝ} (hr : 0 < r) (hz : z ∈ Metric.ball 0 r) :
    (Sum.elim 0 z : σ ⊕ Fin g → ℂ) ∈ Metric.ball (0 : σ ⊕ Fin g → ℂ) r := by sorry
