-- Prove2me | Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagIntOne_eq_zero_of_isHomogeneous_b96451464597
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagIntOne_eq_zero_of_isHomogeneous_b96451464597
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:32.005886+00:00
-- url     : https://prove2.me/theorems/6e6c297c-7888-4d2a-bddb-199069982de2
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int One eq zero of is Homogeneous b96451464597: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag In
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int One eq zero of is Homogeneous b96451464597 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int One eq zero of is Homogeneous b96451464597 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L95-L99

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagIntOne_eq_zero_of_isHomogeneous_b96451464597 {q : MvPolynomial (Fin N) ℚ} {D : ℕ} (hq : q.IsHomogeneous D)
    (hD : (rhoOne N).degree ≠ D) : flagIntOne N q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«flagIntOne_eq_zero_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagIntOne_eq_zero_of_isHomogeneous_b96451464597
