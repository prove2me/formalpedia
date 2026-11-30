-- Prove2me | Theorems.hex_8d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:04.253045+00:00
-- url     : https://prove2.me/theorems/8d615351-12f8-5d7f-9381-04d097a4af65
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int unit e5e6b33a32fe: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int unit e5e6b33a32fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int unit e5e6b33a32fe construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int unit e5e6b33a32fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L72-L77

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe {k : ℕ} :
    flagInt Unit N (muPoly Unit N j ^ k * monomial (rhoBlock Unit N j) 1) =
      flagIntOne N (muOne N j ^ k * monomial (rhoBlockOne N j) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«flagInt_unit» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe
