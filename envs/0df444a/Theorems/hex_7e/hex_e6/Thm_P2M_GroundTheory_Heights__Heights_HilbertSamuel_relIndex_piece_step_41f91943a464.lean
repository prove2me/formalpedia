-- Prove2me | Theorems.hex_7e.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_piece_step_41f91943a464
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_piece_step_41f91943a464
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:50.204336+00:00
-- url     : https://prove2.me/theorems/7ee6c43a-296d-4529-9ef9-0f5b60c5bbf6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index piece step 41f91943a464: P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index piece step 41f91943a464
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index piece step 41f91943a464 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index piece step 41f91943a464 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L118-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L118-L183

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance 2000] lexDecEq
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_piece_step_41f91943a464 {F q : Ideal (MRing ι)} (hF : IsMultiHomogIdeal F) {f : MRing ι}
    {c : K → ℕ} (hf : IsMultiHomog f c) (hq : ∀ g, g ∈ q ↔ g * f ∈ F) {a : K → ℕ}
    (hca : ∀ k, c k ≤ a k) :
    (F.restrictScalars ℤ ⊓ mHom ι a).toAddSubgroup.relIndex
      ((F ⊔ Ideal.span {f}).restrictScalars ℤ ⊓ mHom ι a).toAddSubgroup =
      Nat.card (mPiece q (a - c)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«relIndex_piece_step» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_piece_step_41f91943a464
