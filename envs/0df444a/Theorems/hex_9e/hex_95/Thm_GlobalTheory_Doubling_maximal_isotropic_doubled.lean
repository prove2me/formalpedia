-- Prove2me | Theorems.hex_9e.hex_95.Thm_GlobalTheory_Doubling_maximal_isotropic_doubled
-- name    : GlobalTheory.Doubling.maximal_isotropic_doubled
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:08.986785+00:00
-- url     : https://prove2.me/theorems/9e95ca36-ff54-5d2a-ab35-c7fd57167297
-- title:
--   Doubling: maximal isotropic doubled
-- statement:
--   The Doubling construction uses the maximal isotropic doubled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L179-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L179-L296

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.Doubling.maximal_isotropic_doubled (E : Type) [Field E] (c : E ≃+* E) (r : ℕ)
    (J : Matrix (Fin r) (Fin r) E) (hc : ∀ x, c (c x) = x) (hJ : J.det ≠ 0)
    (_hJh : J.transpose.map c = J) (Y : Submodule E ((Fin r → E) × (Fin r → E)))
    (hY : Module.finrank E Y = r)
    (hiso : ∀ y ∈ Y, ∀ y' ∈ Y, (fun i => c (y.1 i)) ⬝ᵥ J.mulVec y'.1 =
      (fun i => c (y.2 i)) ⬝ᵥ J.mulVec y'.2) :
    (Module.finrank E (Y.comap (LinearMap.inl E _ _)) =
        Module.finrank E (Y.comap (LinearMap.inr E _ _))) ∧
      Y.map (LinearMap.fst E _ _) = ⨅ x ∈ Y.comap (LinearMap.inl E _ _),
        LinearMap.ker ((Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j))) ∧
      (Y.comap (LinearMap.inl E _ _) = ⊥ ↔ ∃ g : GL (Fin r) E,
        ((g : Matrix (Fin r) (Fin r) E).map c).transpose * J * (g : Matrix (Fin r) (Fin r) E) = J ∧
          ∀ y, y ∈ Y ↔ y.2 = (g : Matrix (Fin r) (Fin r) E).mulVec y.1) := by sorry
