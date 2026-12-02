-- Prove2me | Theorems.hex_d6.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_ballB_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.ballB_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:41.860697+00:00
-- url     : https://prove2.me/theorems/d695b4dc-2185-55ae-9c9c-ccb384aa46c4
-- title:
--   Ball Hess: ball B apply
-- statement:
--   The Ball Hess construction uses the ball B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L264-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L264-L265

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_84.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallHess
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.ballB_apply (q : Ψ × Fin j × Fin j' ≃ Fin n) (τ : Ψ) (u v : Fin n → ℂ) :
    ballB q τ u v = (ballMat q u τ)ᴴ * ballMat q v τ := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.ballB_apply
