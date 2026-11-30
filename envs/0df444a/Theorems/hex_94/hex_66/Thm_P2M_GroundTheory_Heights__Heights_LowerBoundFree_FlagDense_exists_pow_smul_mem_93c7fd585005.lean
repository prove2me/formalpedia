-- Prove2me | Theorems.hex_94.hex_66.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_pow_smul_mem_93c7fd585005
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_pow_smul_mem_93c7fd585005
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:43.33616+00:00
-- url     : https://prove2.me/theorems/94669c35-2c97-4cdd-8862-beb42efb604b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists pow smul mem 93c7fd585005: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists pow smul mem 93c7fd585005
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists pow smul mem 93c7fd585005 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense exists pow smul mem 93c7fd585005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L87-L95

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_pow_smul_mem_93c7fd585005 {c : (k : K) → ι k} {W : ChartBundle ℤ (segreCoord y) N E} {f : Ω}
    {b : Fin N → E} (hfr : IsFrameOver y W c f b) (p : Fin N) : ∃ n : ℕ, f ^ n • b p ∈ W.lat c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«exists_pow_smul_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_pow_smul_mem_93c7fd585005
