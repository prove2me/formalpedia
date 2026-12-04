-- Prove2me | Theorems.hex_d0.hex_e9.Thm_GlobalTheory_VacCore_conj_mul_eq_zero_of_line
-- name    : GlobalTheory.VacCore.conj_mul_eq_zero_of_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:01:21.469081+00:00
-- url     : https://prove2.me/theorems/d0e9d1d4-5c48-5a17-8e20-9d1e1e53e92e
-- title:
--   Vac Core: conj mul eq zero of line
-- statement:
--   The Vac Core construction uses the conj mul eq zero of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzComplexStructureVacuumSolutionEqSmul.lean#L41-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzComplexStructureVacuumSolutionEqSmul.lean#L41-L88

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_73.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzComplexStructureVacuumSolutionEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacCore

theorem GlobalTheory.VacCore.conj_mul_eq_zero_of_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f g : SchwartzMap V ℂ) (y₀ : V) (hy : y₀ ≠ 0)
    (h : ∀ z, fderiv ℝ f z y₀ * (starRingEnd ℂ) (g z) + f z * (starRingEnd ℂ) (fderiv ℝ g z y₀) = 0) :
    ∀ z, f z * (starRingEnd ℂ) (g z) = 0 := by sorry
