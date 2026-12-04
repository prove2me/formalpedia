-- Prove2me | Theorems.hex_9b.hex_4c.Thm_GlobalTheory_FrobDescent_coeff_dvd
-- name    : GlobalTheory.FrobDescent.coeff_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:54:05.623372+00:00
-- url     : https://prove2.me/theorems/9b4c2299-1405-5797-a3ff-e58ccff88508
-- title:
--   Frob Descent: coeff dvd
-- statement:
--   The Frob Descent construction uses the coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L292-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L292-L323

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

theorem GlobalTheory.FrobDescent.coeff_dvd {σ₀ : LetA O n → A} (hσ₀ : ∀ f, σ f = ι (σ₀ f)) (ht : σ letπ = t) (hu : IsUnit t)
    (h0 : ∀ c, Near ι p t 1 (σ (cst c)) → ∀ i, (p : O) ∣ c i) (m : ℕ) (f : LetA O n)
    (hf : Near ι p t m (σ f)) : ∀ i, ∀ j < m, (p : O) ∣ coeff j (f i) := by sorry
