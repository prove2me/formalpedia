-- Prove2me | Theorems.hex_d6.hex_80.Thm_GlobalTheory_Petersson_smoothing_mem_bddForms
-- name    : GlobalTheory.Petersson.smoothing_mem_bddForms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:44:51.217978+00:00
-- url     : https://prove2.me/theorems/d680c1b3-3468-5cf0-a9b5-29850f3d15eb
-- title:
--   Petersson: smoothing mem bdd Forms
-- statement:
--   The Petersson construction uses the smoothing mem bdd Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemBddFormsOfWithSmoothings.lean#L188-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemBddFormsOfWithSmoothings.lean#L188-L197

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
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
open GlobalTheory.CuspQuot GlobalTheory.AutGrowth
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] {α β : Lie E a → ℂ}

theorem GlobalTheory.Petersson.smoothing_mem_bddForms (hα : IsTest (invSet E a) α) (h : φ ∈ bddForms E a ω) :
    smoothing ν α φ ∈ bddForms E a ω := by sorry
