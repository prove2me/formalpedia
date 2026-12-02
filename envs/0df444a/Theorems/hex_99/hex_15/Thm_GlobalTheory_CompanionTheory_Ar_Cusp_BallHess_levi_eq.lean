-- Prove2me | Theorems.hex_99.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_levi_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.levi_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:27.749554+00:00
-- url     : https://prove2.me/theorems/991525d6-0a62-5afd-8cc0-e54ae536532d
-- title:
--   Ball Hess: levi eq
-- statement:
--   The Ball Hess construction uses the levi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L193-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L193-L222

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.levi_eq {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Z U V : Matrix a b ℂ) (hZ : (1 - Zᴴ * Z).PosDef) :
    (((hP Z U V + hP Z (Complex.I • U) (Complex.I • V) : ℝ) : ℂ) +
      Complex.I * ((hP Z U (Complex.I • V) - hP Z (Complex.I • U) V : ℝ) : ℂ)) / 4 =
    trace ((1 - Zᴴ * Z)⁻¹ * Vᴴ * (1 - Z * Zᴴ)⁻¹ * U) := by sorry
