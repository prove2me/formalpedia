-- Prove2me | Theorems.hex_49.hex_49.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:13.296481+00:00
-- url     : https://prove2.me/theorems/4949bc30-4526-50f9-b252-b5919e82e312
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg sp e A 37e78badf54f: P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg sp e A 37e78badf54f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg sp e A 37e78badf54f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg sp e A 37e78badf54f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L217-L219

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f : sp F Ψ h ∘ eA Ψ h = fun p => φA F Ψ h (FlagRatioTrdeg.specAll F Ψ j p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HodgeFlagMinorTrdeg».«sp_eA» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f
