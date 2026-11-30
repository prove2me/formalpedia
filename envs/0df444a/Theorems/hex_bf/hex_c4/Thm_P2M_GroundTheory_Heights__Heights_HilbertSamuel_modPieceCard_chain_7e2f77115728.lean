-- Prove2me | Theorems.hex_bf.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_chain_7e2f77115728
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_chain_7e2f77115728
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:45.297851+00:00
-- url     : https://prove2.me/theorems/bfc4c252-7e99-5102-a214-f2e5cfb523b4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card chain 7e2f77115728: P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card chain 7e2f77115728
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card chain 7e2f77115728 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card chain 7e2f77115728 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L185-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L185-L227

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_chain_7e2f77115728 (a : K → ℕ) (J₁ : Ideal (MRing ι)) :
    ∀ (N : ℕ) (F : Fin (N + 1) → Ideal (MRing ι)) (f : Fin N → MRing ι) (c : Fin N → K → ℕ)
      (q : Fin N → Ideal (MRing ι)), IsMultiHomogIdeal (F 0) → F (Fin.last N) = J₁ →
      (∀ j, IsMultiHomog (f j) (c j) ∧ F j.succ = F j.castSucc ⊔ Ideal.span {f j} ∧
        ∀ g, g ∈ q j ↔ g * f j ∈ F j.castSucc) →
      (∀ j k, c j k ≤ a k) →
      modPieceCard J₁ (F 0) a = ∏ j, Nat.card (mPiece (q j) (a - c j))
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«modPieceCard_chain» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_chain_7e2f77115728
