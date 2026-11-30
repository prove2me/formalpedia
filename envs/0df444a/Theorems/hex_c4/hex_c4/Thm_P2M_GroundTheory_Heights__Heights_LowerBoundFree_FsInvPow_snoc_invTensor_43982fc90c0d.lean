-- Prove2me | Theorems.hex_c4.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_snoc_invTensor_43982fc90c0d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_snoc_invTensor_43982fc90c0d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:12.258167+00:00
-- url     : https://prove2.me/theorems/c4c471e7-7fff-4c75-8bec-141dd001ae57
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow snoc inv Tensor 43982fc90c0d: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow snoc inv Tensor 43982fc90c0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow snoc inv Tensor 43982fc90c0d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow snoc inv Tensor 43982fc90c0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L75-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L75-L97

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_snoc_invTensor_43982fc90c0d (II : IntersectionSystem) (hII : IsIntersectionSystem II) (P : Ideal (MRing ι)) (n : ℕ)
    (L : Fin n → HermLine ι) (hP : IsArithVar P (n + 1)) (hL : ∀ j, IsSmoothHerm (L j)) :
    II K ι P (n + 1) (Fin.snoc L (invTensor ι)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«snoc_invTensor» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_snoc_invTensor_43982fc90c0d
