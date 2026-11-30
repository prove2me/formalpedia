-- Prove2me | Theorems.hex_66.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Conj_star_expCover
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Conj.star_expCover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:48:42.110851+00:00
-- url     : https://prove2.me/theorems/6662fb01-0c98-49a3-ba69-e063a65d1e51
-- title:
--   Conj: star exp Cover
-- statement:
--   The Conj construction uses the star exp Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DifferentiableOnStarStar.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DifferentiableOnStarStar.lean#L33-L38

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Conj
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.Regular
variable {n a : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Conj.star_expCover (w : Fin n → ℂ) : star (expCover a w) = expCover a (star w) := by sorry
