-- Prove2me | Theorems.hex_89.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_monomial_f3717a2e224e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_monomial_f3717a2e224e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:38:18.907851+00:00
-- url     : https://prove2.me/theorems/898f9d57-dd85-4194-a140-19f458cfef46
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map monomial f3717a2e224e: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map monomial f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map monomial f3717a2e224e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map monomial f3717a2e224e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L49-L58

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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_monomial_f3717a2e224e (y : (Σ k, ι k) → Ω) (e : (Σ k, ι k) →₀ ℕ) (a : ℤ) :
    mConeMap y (monomial e a) = monomial (mdeg e) ((a : Ω) * e.prod fun p n => y p ^ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«mConeMap_monomial» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_monomial_f3717a2e224e
