-- Prove2me | Theorems.hex_da.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_contDiff_evalMap_1e0b3adc237d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_contDiff_evalMap_1e0b3adc237d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:34:55.637246+00:00
-- url     : https://prove2.me/theorems/da058ce5-cc64-51d1-906a-852223b07240
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth cont Diff eval Map 1e0b3adc237d: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth cont Diff eval Map 1e0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth cont Diff eval Map 1e0b3adc237d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth cont Diff eval Map 1e0b3adc237d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L21-L26

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_contDiff_evalMap_1e0b3adc237d (t : MRing ι) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, ι k) → ℂ => eval z (map (Int.castRingHom ℂ) t)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«contDiff_evalMap» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_contDiff_evalMap_1e0b3adc237d
