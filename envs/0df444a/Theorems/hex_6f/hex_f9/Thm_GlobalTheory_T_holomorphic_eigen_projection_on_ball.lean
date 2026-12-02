-- Prove2me | Theorems.hex_6f.hex_f9.Thm_GlobalTheory_T_holomorphic_eigen_projection_on_ball
-- name    : GlobalTheory.T.holomorphic_eigen_projection_on_ball
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:33:43.722427+00:00
-- url     : https://prove2.me/theorems/6ff99999-18f7-557a-bed5-99a930dd15e8
-- title:
--   T: holomorphic eigen projection on ball
-- statement:
--   The T construction uses the holomorphic eigen projection on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicEigenProjectionOnBallStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicEigenProjectionOnBallStatement.lean#L15-L16

import Mathlib
import Definitions.hex_e7.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicEigenProjectionOnBall
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_07.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicEigenProjectionOnBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_eigen_projection_on_ball : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (τ : Ψ) (y : Fin (j + j') → ℂ), DifferentiableOn ℂ (fun t => C.pPart (F.R t) τ y) (ballDom F.q) := by sorry
