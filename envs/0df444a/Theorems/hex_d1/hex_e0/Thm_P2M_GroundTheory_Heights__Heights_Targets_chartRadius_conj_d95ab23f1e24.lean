-- Prove2me | Theorems.hex_d1.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Targets_chartRadius_conj_d95ab23f1e24
-- name    : P2M_GroundTheory_Heights__Heights_Targets_chartRadius_conj_d95ab23f1e24
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:13:01.760638+00:00
-- url     : https://prove2.me/theorems/d1e04cc4-2eb7-4f64-9e33-b8a3f6ce1403
-- title:
--   P2 M Ground Theory Heights  Heights Targets chart Radius conj d95ab23f1e24: P2 M Ground Theory Heights  Heights Targets chart Radius conj d95ab23f1e24
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets chart Radius conj d95ab23f1e24 construction uses the P2 M Ground Theory Heights  Heights Targets chart Radius conj d95ab23f1e24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L31-L35

import Mathlib
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
import Definitions.hex_9c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFieldNumber
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_99.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_chartRadius_conj_d95ab23f1e24 (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (hA : IsConjInvariantH A) (c : ∀ k, ι k)
    (z : (Σ k, ι k) → ℂ) : chartRadius A c (fun p => (starRingEnd ℂ) (z p)) = chartRadius A c z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«chartRadius_conj» := P2M_GroundTheory_Heights__Heights_Targets_chartRadius_conj_d95ab23f1e24
