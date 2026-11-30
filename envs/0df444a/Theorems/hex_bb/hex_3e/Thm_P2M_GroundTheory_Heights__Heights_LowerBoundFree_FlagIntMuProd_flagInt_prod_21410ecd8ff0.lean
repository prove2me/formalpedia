-- Prove2me | Theorems.hex_bb.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:22.732395+00:00
-- url     : https://prove2.me/theorems/bb3eaa45-329f-4dce-9742-d0b2536c0041
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int prod 21410ecd8ff0: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int prod 21410ecd8ff0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int prod 21410ecd8ff0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int prod 21410ecd8ff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L86-L93

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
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
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0 (q : Ψ → MvPolynomial (Fin N) ℚ) :
    flagInt Ψ N (∏ τ, rename (sliceEmb τ) (q τ)) = ∏ τ, flagIntOne N (q τ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«flagInt_prod» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0
