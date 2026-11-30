-- Prove2me | Theorems.hex_b6.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_apply_eq_of_cross_b2b040601a29
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_apply_eq_of_cross_b2b040601a29
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:10.122135+00:00
-- url     : https://prove2.me/theorems/b660a8ce-161d-5f30-a0d1-30eee20fae5c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle apply eq of cross b2b040601a29: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle apply
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle apply eq of cross b2b040601a29 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle apply eq of cross b2b040601a29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L31-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L31-L74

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_apply_eq_of_cross_b2b040601a29 (P : Ideal (MRing ι)) {f g f' g' : MRing ι} {W : Ideal (MRing ι)} [hW : W.IsPrime]
    (hf' : f' ∉ W) (hg' : g' ∉ W) (hrel : f * g' - f' * g ∈ P) : divCycle P f W = divCycle P g W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«divCycle_apply_eq_of_cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_apply_eq_of_cross_b2b040601a29
