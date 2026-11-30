-- Prove2me | Theorems.hex_c1.hex_71.Thm_GlobalTheory_Mean4O_InhabCalc_exists_calc
-- name    : GlobalTheory.Mean4O.InhabCalc.exists_calc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:59.576152+00:00
-- url     : https://prove2.me/theorems/c171aa6f-502a-5b43-8241-96994fd03c3c
-- title:
--   Inhab Calc: exists calc
-- statement:
--   The Inhab Calc construction uses the exists calc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassPotential.lean#L474-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassPotential.lean#L474-L477

import Mathlib
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InhabCalc
variable {e : ℕ} (M : Man e)
variable {I : Type} [Fintype I] (P : I → M.Pot)
variable (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))

theorem GlobalTheory.Mean4O.InhabCalc.exists_calc (M : Man e) {I : Type} [Fintype I] (P : I → M.Pot) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ)) :
    ∃ (K : Calc M) (c : I → K.V), (∀ i σ, LeviEq (M.A σ) (K.c1 (c i) σ) (P i σ)) ∧
      ∀ i, P i = M.Om → (∃ σ, Nonempty (M.X σ)) → 0 < K.num (Fin.cons (K.ar fun _ _ => 1) fun _ => c i) := by sorry
