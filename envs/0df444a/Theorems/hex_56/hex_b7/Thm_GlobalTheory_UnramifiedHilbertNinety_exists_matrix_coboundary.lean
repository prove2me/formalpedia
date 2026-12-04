-- Prove2me | Theorems.hex_56.hex_b7.Thm_GlobalTheory_UnramifiedHilbertNinety_exists_matrix_coboundary
-- name    : GlobalTheory.UnramifiedHilbertNinety.exists_matrix_coboundary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:17:22.617125+00:00
-- url     : https://prove2.me/theorems/56b73d12-c6c8-5835-8cb6-45b5a14c097f
-- title:
--   Unramified Hilbert Ninety: exists matrix coboundary
-- statement:
--   The Unramified Hilbert Ninety construction uses the exists matrix coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Hilbert90MatrixCoboundaryCharPFiniteLevel.lean#L34-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Hilbert90MatrixCoboundaryCharPFiniteLevel.lean#L34-L131

import Mathlib
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnramifiedHilbertNinety
open GlobalTheory.UnramifiedCrys

theorem GlobalTheory.UnramifiedHilbertNinety.exists_matrix_coboundary (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] (R : Type)
    [CommRing R] [IsDomain R] [CharP R p] (ρ : G →* (R ≃+* R)) (m : ℕ) (hm : 0 < m)
    (hfin : Finite (G ⧸ fixer ρ p m)) (r : ℕ) (M : G →* Matrix (Fin r) (Fin r) R)
    (hρ : ∀ g h i j, ρ g (M h i j) = M h i j) (hM : ∀ h i j, M h i j ^ p ^ m = M h i j)
    (hMN : ∀ g ∈ fixer ρ p m, M g = 1) :
    ∃ W : Matrix (Fin r) (Fin r) R, IsUnit W.det ∧ (∀ i j, W i j ^ p ^ m = W i j) ∧
      ∀ g, M g * W.map (ρ g) = W := by sorry
