-- Prove2me | Theorems.hex_9b.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_none_95dd01481a4d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_none_95dd01481a4d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:49.44129+00:00
-- url     : https://prove2.me/theorems/9bafd1e3-01bd-56d3-a4b2-5e63b3da4167
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric extend some none 95dd01481a4d: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric extend some none 95dd01481a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric extend some none 95dd01481a4d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric extend some none 95dd01481a4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L106-L108

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_none_95dd01481a4d {α : Type} [Zero α] (a : K → α) :
    Function.extend (some : K → Option K) a 0 none = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«extend_some_none» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_none_95dd01481a4d
