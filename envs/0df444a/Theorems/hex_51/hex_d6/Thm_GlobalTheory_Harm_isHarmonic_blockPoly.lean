-- Prove2me | Theorems.hex_51.hex_d6.Thm_GlobalTheory_Harm_isHarmonic_blockPoly
-- name    : GlobalTheory.Harm.isHarmonic_blockPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:07.799165+00:00
-- url     : https://prove2.me/theorems/51d61ae8-7971-40fc-9ab6-57efadcb0b81
-- title:
--   Harm: is Harmonic block Poly
-- statement:
--   The Harm construction uses the is Harmonic block Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L182-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L182-L203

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

theorem GlobalTheory.Harm.isHarmonic_blockPoly [Fintype κ] [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ)
    (h : ∀ t i j a b, c t i ≠ 0 → c' t j ≠ 0 → col t i a ≠ col' t j b) :
    IsHarmonic (blockPoly R c c' col col') := by sorry
