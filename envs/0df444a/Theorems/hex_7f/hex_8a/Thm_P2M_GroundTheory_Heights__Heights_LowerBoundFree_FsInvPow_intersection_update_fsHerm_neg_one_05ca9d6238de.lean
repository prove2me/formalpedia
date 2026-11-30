-- Prove2me | Theorems.hex_7f.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_intersection_update_fsHerm_neg_one_05ca9d6238de
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_intersection_update_fsHerm_neg_one_05ca9d6238de
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:59.8331+00:00
-- url     : https://prove2.me/theorems/7f8a6436-22a3-4187-a108-48afcbaf2f03
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow intersection update fs Herm neg one 05ca9d6238de: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow intersection update fs
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow intersection update fs Herm neg one 05ca9d6238de construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow intersection update fs Herm neg one 05ca9d6238de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L99-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L99-L133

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_intersection_update_fsHerm_neg_one_05ca9d6238de (II : IntersectionSystem) (hII : IsIntersectionSystem II) (P : Ideal (MRing ι)) (n : ℕ)
    (M : Fin (n + 1) → HermLine ι) (hP : IsArithVar P (n + 1)) (hM : ∀ i, IsSmoothHerm (M i))
    (j : Fin (n + 1)) :
    II K ι P (n + 1) (Function.update M j (fsHerm ι fun _ => -1)) =
      -II K ι P (n + 1) (Function.update M j (GroundTheory.Heights₂.Heights.fsMulti ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«intersection_update_fsHerm_neg_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_intersection_update_fsHerm_neg_one_05ca9d6238de
