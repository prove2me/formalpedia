-- Prove2me | Theorems.hex_ab.hex_d1.Thm_GlobalTheory_BdDim_intRelation_coeff_eq_zero
-- name    : GlobalTheory.BdDim.intRelation_coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:31.390366+00:00
-- url     : https://prove2.me/theorems/abd1e307-d25c-57c0-a0e4-1fecb301bf85
-- title:
--   Bd Dim: int Relation coeff eq zero
-- statement:
--   The Bd Dim construction uses the int Relation coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBoundSpecializes.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBoundSpecializes.lean#L12-L38

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_cf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open GlobalTheory GlobalTheory.BdDim

theorem GlobalTheory.BdDim.intRelation_coeff_eq_zero {A K L ι : Type} [CommRing A] [Field K] [Field L] (φ : A →+* K) (ψ : A →+* L)
    (hker : ∀ a, φ a = 0 → ψ a = 0) (y : ι → A)
    (ht : ∀ Q : MvPolynomial ι ℤ, aeval (fun i => ψ (y i)) Q = 0 → ∀ m, ((Q.coeff m : ℤ) : L) = 0)
    (n : ℕ) : ∀ P : MvPolynomial ι ℤ, aeval (fun i => φ (y i)) P = 0 → ∀ m, (P.coeff m).natAbs ≤ n →
      ((P.coeff m : ℤ) : K) = 0 := by sorry
