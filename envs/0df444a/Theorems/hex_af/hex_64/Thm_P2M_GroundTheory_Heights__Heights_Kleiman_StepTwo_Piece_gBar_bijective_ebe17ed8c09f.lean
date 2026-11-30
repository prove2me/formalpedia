-- Prove2me | Theorems.hex_af.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:39.304454+00:00
-- url     : https://prove2.me/theorems/af6403d9-6794-4814-9950-f1437f9b6163
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar bijective ebe17ed8c09f: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar bijective ebe17ed8c09f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar bijective ebe17ed8c09f construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar bijective ebe17ed8c09f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L467-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L467-L485

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x)
  (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f (hpp : pp.IsPrime) (hg : g ∈ N₁.piece e)
    (hN : ∀ c, N₁.piece c = N₀.piece c ⊔ Submodule.span S
      {z | ∃ (f : Poly S N) (d : ℕ), f.IsHomogeneous d ∧ e + d = c ∧ z = aeval x f • g})
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) : Function.Bijective (gBar N₀ N₁ Q c hg hiff I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«gBar_bijective» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
