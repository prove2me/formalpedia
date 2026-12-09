-- Prove2me | Theorems.hex_6f.hex_af.Thm_GlobalTheory_Petersson_pet_add_left
-- name    : GlobalTheory.Petersson.pet_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:44:38.079778+00:00
-- url     : https://prove2.me/theorems/6faf6812-12d2-5c56-b488-c1de768f4eed
-- title:
--   Petersson: pet add left
-- statement:
--   The Petersson construction uses the pet add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemBddFormsOfWithSmoothings.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemBddFormsOfWithSmoothings.lean#L102-L106

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Theorems.hex_2c.hex_40.Thm_Formalism_IndefR_Arith_FormsL_pet_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Petersson
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} {φ ψ F : GA E a → ℂ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]

theorem GlobalTheory.Petersson.pet_add_left (hω : ω.IsUnitary) {φ' : GA E a → ℂ} (h : φ ∈ bddForms E a ω) (h1 : φ' ∈ bddForms E a ω)
    (h' : ψ ∈ bddForms E a ω) :
    pet (latticeGL E a) μ (φ + φ') ψ = pet (latticeGL E a) μ φ ψ + pet (latticeGL E a) μ φ' ψ := by sorry
