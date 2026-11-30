-- Prove2me | Theorems.hex_4f.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_exists_value_0bcb694f462f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_exists_value_0bcb694f462f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:31.014591+00:00
-- url     : https://prove2.me/theorems/4fbeed94-75f3-5bad-a2a0-3909057f8368
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos exists value 0bcb694f462f: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos exists value 0bcb694f462f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos exists value 0bcb694f462f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos exists value 0bcb694f462f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L69-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L69-L194

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_exists_value_0bcb694f462f {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) {p : ℕ} (hp : p ≠ 0) {b : K → ℤ} {f g : MRing ι}
    (hV : IsVerticalDivisorAt (mCoordIdeal y) p b f g) (c : (k : K) → ι k)
    (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) :
    ∃ v, v ≠ 0 ∧ IsValueAt y (aeval y f / aeval y g * chartMono y c (-b)) z v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«exists_value» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_exists_value_0bcb694f462f
