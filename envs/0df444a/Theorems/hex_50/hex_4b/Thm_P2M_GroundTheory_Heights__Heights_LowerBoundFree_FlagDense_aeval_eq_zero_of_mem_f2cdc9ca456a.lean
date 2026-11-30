-- Prove2me | Theorems.hex_50.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_aeval_eq_zero_of_mem_f2cdc9ca456a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_aeval_eq_zero_of_mem_f2cdc9ca456a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:23.458097+00:00
-- url     : https://prove2.me/theorems/504bce61-87b4-504a-acfd-20d94baf9f86
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense aeval eq zero of mem f2cdc9ca456a: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense aeval eq zero of mem f2cdc9ca456a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense aeval eq zero of mem f2cdc9ca456a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense aeval eq zero of mem f2cdc9ca456a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L24-L30

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
import Theorems.hex_38.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_DualCurvePointAlt_aeval_eq_zero_of_mem_3ac1f31f332f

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
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_aeval_eq_zero_of_mem_f2cdc9ca456a {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (hm : g ∈ mCoordIdeal y) :
    aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_aeval_eq_zero_of_mem_f2cdc9ca456a
