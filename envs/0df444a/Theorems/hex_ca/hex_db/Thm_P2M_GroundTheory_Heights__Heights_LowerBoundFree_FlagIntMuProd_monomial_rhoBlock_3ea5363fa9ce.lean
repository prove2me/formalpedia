-- Prove2me | Theorems.hex_ca.hex_db.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:07.292713+00:00
-- url     : https://prove2.me/theorems/cadb4577-cf67-5360-9fee-9ec96d3b27b5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod monomial rho Block 3ea5363fa9ce: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod monomial rho Block 3ea5363f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod monomial rho Block 3ea5363fa9ce construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod monomial rho Block 3ea5363fa9ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L31-L37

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce :
    (monomial (rhoBlock Ψ N j) (1 : ℚ) : RootPoly Ψ N) =
      ∏ τ, rename (sliceEmb τ) (monomial (rhoBlockOne N j) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«monomial_rhoBlock» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce
