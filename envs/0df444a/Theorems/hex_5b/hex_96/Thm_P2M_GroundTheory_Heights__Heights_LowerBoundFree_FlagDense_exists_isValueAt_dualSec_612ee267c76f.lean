-- Prove2me | Theorems.hex_5b.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:30.043483+00:00
-- url     : https://prove2.me/theorems/5b968e2f-6b88-5f65-aa89-1f492e1885ed
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists is Value At dual Sec 612ee267c76f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists is Value At dual Sec 61
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists is Value At dual Sec 612ee267c76f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists is Value At dual Sec 612ee267c76f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L97-L108

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f {c : (k : K) → ι k} {W : ChartBundle ℤ (segreCoord y) N E} {bt : K → ℤ}
    {r : ℕ} {φ : E [⋀^Fin r]→ₗ[Ω] Ω} (hφ : IndefiniteRowSideFullHecke.LowerBoundFree.IsDualSectionOver y W c bt φ) {f : Ω}
    {b : Fin N → E} (hfr : IsFrameOver y W c f b) (hzP : z ∈ mcPts (mCoordIdeal y))
    (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) (hf : IsUnitAt y f z) (q : Fin r → Fin N) :
    ∃ v, IsValueAt y (φ (b ∘ q) * IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor y c bt) z v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«exists_isValueAt_dualSec» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f
