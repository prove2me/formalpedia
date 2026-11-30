-- Prove2me | Theorems.hex_72.hex_43.Thm_GlobalTheory_Harm_blockPoly_ne_zero
-- name    : GlobalTheory.Harm.blockPoly_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:42.616312+00:00
-- url     : https://prove2.me/theorems/7243aa25-221a-5804-bbc8-ad3e6ca7a369
-- title:
--   Harm: block Poly ne zero
-- statement:
--   The Harm construction uses the block Poly ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L255-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L255-L262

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

theorem GlobalTheory.Harm.blockPoly_ne_zero [Fintype T] [Nontrivial R] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ)
    (h : ∀ t i j a b, c t i ≠ 0 → c t j ≠ 0 → col t i a = col t j b → a.val = b.val)
    (h' : ∀ t i j a b, c' t i ≠ 0 → c' t j ≠ 0 → col' t i a = col' t j b → a.val = b.val) :
    blockPoly R c c' col col' ≠ 0 := by sorry
