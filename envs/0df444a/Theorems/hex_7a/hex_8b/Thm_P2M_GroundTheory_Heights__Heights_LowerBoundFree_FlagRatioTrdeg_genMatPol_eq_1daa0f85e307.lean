-- Prove2me | Theorems.hex_7a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:54:57.737936+00:00
-- url     : https://prove2.me/theorems/7a8b10b3-f309-510e-9542-0b1c68468c5e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg gen Mat Pol eq 1daa0f85e307: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg gen Mat Pol eq 1daa0f85e307
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg gen Mat Pol eq 1daa0f85e307 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg gen Mat Pol eq 1daa0f85e307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L99-L102

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307 (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    genMatPol F Ψ n τ = (genMat F n).map (rename fun p : Fin n × Fin n => (τ, p)).toRingHom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«genMatPol_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307
