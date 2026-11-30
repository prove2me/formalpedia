-- Prove2me | Theorems.hex_53.hex_4d.Thm_GlobalTheory_Harm_blockPoly_isWeightedHomogeneous
-- name    : GlobalTheory.Harm.blockPoly_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:46:58.111839+00:00
-- url     : https://prove2.me/theorems/534d3b7b-a6a9-42e1-934f-4192bb85a8f1
-- title:
--   Harm: block Poly is Weighted Homogeneous
-- statement:
--   The Harm construction uses the block Poly is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L205-L216

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}

theorem GlobalTheory.Harm.blockPoly_isWeightedHomogeneous [Fintype T] {M : Type*} [AddCommMonoid M]
    (w : T → Fin p ⊕ Fin q → M) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ) :
    IsWeightedHomogeneous (rowWeight w) (blockPoly R c c' col col')
      (∑ t, ((∑ a, partOf (c t) a • w t (Sum.inl a)) + ∑ b, partOf (c' t) b • w t (Sum.inr b))) := by sorry
