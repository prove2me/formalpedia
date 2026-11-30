-- Prove2me | Theorems.hex_bf.hex_a7.Thm_GlobalTheory_Harm_cross_rowForm
-- name    : GlobalTheory.Harm.cross_rowForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:36.501406+00:00
-- url     : https://prove2.me/theorems/bfa7873e-4049-4fb9-9d42-5f1330b6561f
-- title:
--   Harm: cross row Form
-- statement:
--   The Harm construction uses the cross row Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L99-L105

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
variable [Fintype κ]

theorem GlobalTheory.Harm.cross_rowForm [DecidableEq T] (t t₁ t₂ : T) (a : Fin p) (b : Fin q)
    (r₁ r₂ : Fin p ⊕ Fin q) (v w : κ → R) :
    cross t a b (rowForm t₁ r₁ v) (rowForm t₂ r₂ w : Poly R T p q κ) =
      if (t₁ = t ∧ r₁ = Sum.inl a) ∧ t₂ = t ∧ r₂ = Sum.inr b then C (v ⬝ᵥ w) else 0 := by sorry
