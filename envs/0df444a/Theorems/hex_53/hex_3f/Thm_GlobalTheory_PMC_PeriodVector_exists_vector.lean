-- Prove2me | Theorems.hex_53.hex_3f.Thm_GlobalTheory_PMC_PeriodVector_exists_vector
-- name    : GlobalTheory.PMC.PeriodVector.exists_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:20.399034+00:00
-- url     : https://prove2.me/theorems/533ff7d1-bc38-51bd-9fd6-554c407d6040
-- title:
--   Period Vector: exists vector
-- statement:
--   The Period Vector construction uses the exists vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTatePeriodFiltrationExact.lean#L58-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTatePeriodFiltrationExact.lean#L58-L130

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTatePeriodFiltrationExact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.PeriodVector
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]

theorem GlobalTheory.PMC.PeriodVector.exists_vector [Algebra.IsSeparable Qp K] (χ : G →* Kˣ) (τ : K →ₐ[Qp] LL)
    (ρ : Representation LL G (Fin 1 → LL)) (hρ : ∀ g v, ρ g v = (τ (χ g : K))⁻¹ • v) (Y : BdR)
    (hY : ∀ g, PD.actdR g Y = algebraMap K BdR (χ g : K) * Y) (h1 : Y ∈ PD.Fil 1) (h2 : Y ∉ PD.Fil 2) :
    ∃ x ∈ DdRE PD ρ τ, x ∈ FilV PD (LL := LL) (V := Fin 1 → LL) 1 ∧
      x ∉ FilV PD (LL := LL) (V := Fin 1 → LL) 2 := by sorry
