-- Prove2me | Theorems.hex_91.hex_ab.Thm_GlobalTheory_NL_LatFil_single_mem_iff
-- name    : GlobalTheory.NL.LatFil.single_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:06:35.8333+00:00
-- url     : https://prove2.me/theorems/91ab3a51-0454-5ee1-adda-119d4603d1ac
-- title:
--   Lat Fil: single mem iff
-- statement:
--   The Lat Fil construction uses the single mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeEqFiltrationSumAtLevel.lean#L180-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeEqFiltrationSumAtLevel.lean#L180-L310

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LatFil
variable {LL M R K N : Type} [Field LL] [AddCommGroup M] [Module LL M] [CommRing R] [Ring K] [Module K R]

theorem GlobalTheory.NL.LatFil.single_mem_iff {Fil : ℤ → Submodule K R} {t : R} (anti : Antitone Fil) (exh : ∀ b, ∃ a, b ∈ Fil a)
    (sep : ∀ b, (∀ a, b ∈ Fil a) → b = 0)
    (mul : ∀ a b x y, x ∈ Fil a → y ∈ Fil b → x * y ∈ Fil (a + b))
    (ht : ∀ a b, t * b ∈ Fil (a + 1) ↔ b ∈ Fil a) (htu : IsUnit t) (ι : LL → R) (hι : ∀ c, ι c ∈ Fil 0)
    (ev : PowerSeries LL →+* R)
    (hev : ∀ (e : PowerSeries LL) (N : ℕ),
      ev e - ∑ k ∈ Finset.range N, ι (PowerSeries.coeff k e) * t ^ k ∈ Fil (N : ℤ))
    (hdiv : ∀ (e : PowerSeries LL) (N : ℕ), ev e ∈ Fil (N : ℤ) ↔ PowerSeries.X ^ N ∣ e)
    {n r : ℕ} (hr : r ≤ n) (p : Fin n → M →+ R) (hp : ∀ α c d, p α (c • d) = ι c * p α d)
    (ex : N → ℤ → M) (ψ : N → Fin n → R) (hψ : ∀ x α, ψ x α ∈ Fil 0)
    (hspan : ∀ z : Fin n → R, (∀ α, z α ∈ Fil 0) → ∃ (m : ℕ) (b : Fin m → R) (x : Fin m → N),
      (∀ j, b j ∈ Fil 0) ∧ ∀ α, z α = ∑ j, b j * ψ (x j) α)
    (hrep : ∀ (x : N) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex x r = 0) →
      ∀ α, Rep Fil t (p α) a (ex x) (t ^ a * ψ x α))
    (nb : Fin r → N) (hsupp : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0) (Λ : Submodule LL (ℤ → M))
    (hΛ : ∀ f, f ∈ Λ ↔ ∃ e : Fin r → PowerSeries LL, f = ∑ j, conv (e j) (ex (nb j)))
    (hex : ∀ x, ex x ∈ Λ) (d : M) (m₀ : ℕ) (hfull : ∀ k : ℤ, (m₀ : ℤ) ≤ k → Pi.single k d ∈ Λ) (k : ℤ) :
    Pi.single k d ∈ Λ ↔ ∀ α, p α d ∈ Fil (-k) := by sorry
