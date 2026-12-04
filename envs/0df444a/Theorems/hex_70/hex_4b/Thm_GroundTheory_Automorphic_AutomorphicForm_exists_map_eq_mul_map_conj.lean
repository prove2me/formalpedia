-- Prove2me | Theorems.hex_70.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_map_eq_mul_map_conj
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_map_eq_mul_map_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:45:04.470484+00:00
-- url     : https://prove2.me/theorems/704b3ed2-6e73-5409-a9c3-c63f653eb689
-- title:
--   Automorphic Form: exists map eq mul map conj
-- statement:
--   The Automorphic Form construction uses the exists map eq mul map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L49-L59

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.exists_map_eq_mul_map_conj (P : ℂ[X]) :
    ∃ p : ℝ[X], p.map (algebraMap ℝ ℂ) = P * P.map (starRingEnd ℂ) := by sorry
