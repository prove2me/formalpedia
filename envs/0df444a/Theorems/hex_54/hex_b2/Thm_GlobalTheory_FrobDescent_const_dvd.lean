-- Prove2me | Theorems.hex_54.hex_b2.Thm_GlobalTheory_FrobDescent_const_dvd
-- name    : GlobalTheory.FrobDescent.const_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:54:04.264955+00:00
-- url     : https://prove2.me/theorems/54b2b79e-541e-51f6-bfa9-10c100cfae92
-- title:
--   Frob Descent: const dvd
-- statement:
--   The Frob Descent construction uses the const dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L229-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L229-L290

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare PowerSeries
variable {O E A R : Type} [CommRing O] [CommRing E] [CommRing A] [CommRing R] {n p : ℕ}
variable {ι : A →+* R} {t : R} {σ : LetA O n →+* R}

theorem GlobalTheory.FrobDescent.const_dvd [Nontrivial O] (hn : 0 < n) (hp : 2 ≤ p) {τ : A} (hτ : ι τ = t) {φ : R → R}
    (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x))
    (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
    (tf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (sep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (hO : ∀ c : O, (p : O) ∣ c ∨ ∃ (d : O) (k : ℕ), (p : O) = c * d ∧ (p : O) ∣ d ^ k)
    (hσ : Function.Injective σ) (c : ZMod n → O) (hc : φ^[n] (σ (cst c)) = σ (cst c))
    (h1 : Near ι p t 1 (σ (cst c))) (i : ZMod n) : (p : O) ∣ c i := by sorry
