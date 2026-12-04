-- Prove2me | Theorems.hex_82.hex_79.Thm_GlobalTheory_HWL_MatDecompl_conj_io
-- name    : GlobalTheory.HWL.MatDecompl.conj_io
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:09:23.161781+00:00
-- url     : https://prove2.me/theorems/8279b997-e428-55bf-ad6b-a07da37ae811
-- title:
--   Mat Decompl: conj io
-- statement:
--   The Mat Decompl construction uses the conj io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L443-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L443-L473

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
variable {τ : A} (hτ : ι τ = t) (ht : IsUnit t) (hp : 2 ≤ p) {φ : R →+* R}
  (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x)) {S : Subring R}
  (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
  (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) → (∀ i, Near ι p t (i + k) (f i)) →
    ∃ x ∈ S, ∀ m, Near ι p t (m + k) (x - ∑ i ∈ Finset.range m, f i))
  (hφS : ∀ x ∈ S, φ x ∈ S) {io : E →+* R} (hioS : ∀ e, io e ∈ S)
  (hD : ∀ x ∈ modSub io p, φ x ∈ modSub io p)
  (hpole : ∀ x, ∃ k, Near ι p t 0 (t ^ k * x))
  (h2 : ∀ x ∈ S, ∀ m, ∃ u ∈ perfSub φ (modSub io p) hD, Near ι p t m (x - u))
include hτ ht hp h3 meet comp hφS hioS hpole h2

theorem GlobalTheory.HWL.MatDecompl.conj_io (hφt : (p : R) ∣ t ^ p - φ t) (hJ : ∀ x : R, IsUnit (1 + (p : R) * x))
    (hinv : ∀ X Y : Matrix n n R, X ∈ matS S → X * Y = 1 → Y ∈ matS S)
    (hsat : ∀ x, (p : R) * x ∈ S → x ∈ S)
    (sep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (compS : ∀ x : ℕ → R, (∀ i, x i ∈ S) → ∃ y ∈ S, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : R) ^ i * x i = (p : R) ^ k * r)
    (compE : ∀ x : ℕ → E, ∃ y, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : E) ^ i * x i = (p : E) ^ k * r)
    (hrefl : ∀ e, IsUnit (io e) → IsUnit e)
    (F : Matrix n n R) (hF : F ∈ matS S) (hu : IsUnit F) :
    ∃ e, Conj φ S F (io.mapMatrix e) := by sorry
