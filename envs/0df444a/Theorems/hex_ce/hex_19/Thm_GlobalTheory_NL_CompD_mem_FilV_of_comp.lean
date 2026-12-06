-- Prove2me | Theorems.hex_ce.hex_19.Thm_GlobalTheory_NL_CompD_mem_FilV_of_comp
-- name    : GlobalTheory.NL.CompD.mem_FilV_of_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:18.243781+00:00
-- url     : https://prove2.me/theorems/ce192213-ba3c-51fb-8a60-4bc776f8b883
-- title:
--   Comp D: mem Fil V of comp
-- statement:
--   The Comp D construction uses the mem Fil V of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L369-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L369-L412

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)

theorem GlobalTheory.NL.CompD.mem_FilV_of_comp {E : Type} [Field E] [Algebra Qp E] [Algebra K E] [Algebra E BdR]
    [IsScalarTower Qp E BdR] [IsScalarTower K E BdR] [FiniteDimensional Qp LL]
    (hE : Fintype.card (LL →ₐ[Qp] E) = finrank Qp LL) (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (a : ℤ)
    (hFil : ∀ c : E, ∀ b ∈ PD.Fil a, algebraMap E BdR c * b ∈ PD.Fil a)
    (htr : ∀ σ : LL →ₐ[Qp] E, (∀ k, σ (τ k) = algebraMap K E k) →
      ∃ g, ∀ c, PD.actdR g (ι c) = algebraMap E BdR (σ c))
    (y : T.V ⊗[Qp] BdR) (hy : y ∈ DdRE PD T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a) : y ∈ FilV PD (LL := LL) (V := T.V) a := by sorry
