-- Prove2me | Theorems.hex_9e.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_rename_mem_33471d448a5b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_rename_mem_33471d448a5b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:51.002068+00:00
-- url     : https://prove2.me/theorems/9e635a44-0540-5c0e-a55e-b9a175f012f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric rename mem 33471d448a5b: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric rename mem 33471d448a5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric rename mem 33471d448a5b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric rename mem 33471d448a5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L114-L119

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_rename_mem_33471d448a5b {N : ℕ} {y : (Σ k, ι k) → Ω} (v : Fin N → Ω) {F : MRing ι} (hF : F ∈ mCoordIdeal y) :
    rename (oldV (ι := ι) N) F ∈ mCoordIdeal (addBlock y v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«rename_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_rename_mem_33471d448a5b
