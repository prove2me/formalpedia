-- Prove2me | Theorems.hex_52.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_degree_rhoOne_da62fef6b961
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_degree_rhoOne_da62fef6b961
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:06.902345+00:00
-- url     : https://prove2.me/theorems/5220ee57-451c-559e-9929-83f195a90477
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod degree rho One da62fef6b961: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod degree rho One da62fef6b961
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod degree rho One da62fef6b961 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod degree rho One da62fef6b961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L52-L62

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_degree_rhoOne_da62fef6b961 {N j : ℕ} (hj : j ≤ N) :
    (rhoOne N).degree = j * (N - j) + (rhoBlockOne N j).degree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«degree_rhoOne» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_degree_rhoOne_da62fef6b961
