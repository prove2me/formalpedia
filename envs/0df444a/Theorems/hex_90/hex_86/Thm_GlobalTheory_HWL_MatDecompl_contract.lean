-- Prove2me | Theorems.hex_90.hex_86.Thm_GlobalTheory_HWL_MatDecompl_contract
-- name    : GlobalTheory.HWL.MatDecompl.contract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:36:27.418882+00:00
-- url     : https://prove2.me/theorems/9086ce38-fecc-5c9c-a756-bcc9bb91302b
-- title:
--   Mat Decompl: contract
-- statement:
--   The Mat Decompl construction uses the contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L83-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L83-L116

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

theorem GlobalTheory.HWL.MatDecompl.contract {τ : A} (hτ : ι τ = t) {S : Subring R}
    (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
    (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) → (∀ i, Near ι p t (i + k) (f i)) →
      ∃ x ∈ S, ∀ m, Near ι p t (m + k) (x - ∑ i ∈ Finset.range m, f i))
    (T : Matrix n n R →+ Matrix n n R) (m : ℕ)
    (hT : ∀ k X, NearM ι p t (k + m) X → NearM ι p t (k + 1 + m) (T X))
    (hTS : ∀ X ∈ matS S, T X ∈ matS S) (y : Matrix n n R) (hy : y ∈ matS S)
    (hy' : NearM ι p t m y) :
    ∃ z ∈ matS S, NearM ι p t m z ∧ ∃ r, z = y + T z + (p : R) • r := by sorry
