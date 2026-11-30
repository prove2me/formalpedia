-- Prove2me | Theorems.hex_d8.hex_3a.Thm_P2M_GlobalTheory_PD__Multi_D_mem_omB_regForms_d06c512f0eae
-- name    : P2M_GlobalTheory_PD__Multi_D_mem_omB_regForms_d06c512f0eae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:16.878257+00:00
-- url     : https://prove2.me/theorems/d83a9794-9992-47d8-9c5f-7bb8f68d612d
-- title:
--   P2 M Global Theory PD  Multi D mem om B reg Forms d06c512f0eae: P2 M Global Theory PD  Multi D mem om B reg Forms d06c512f0eae
-- statement:
--   The P2 M Global Theory PD  Multi D mem om B reg Forms d06c512f0eae construction uses the P2 M Global Theory PD  Multi D mem om B reg Forms d06c512f0eae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraEqRangeExteriorPower.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraEqRangeExteriorPower.lean#L24-L27

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_59.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraEqRangeExteriorPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD

theorem P2M_GlobalTheory_PD__Multi_D_mem_omB_regForms_d06c512f0eae {k K : Type} [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) (q : ℕ)
    (w : Fin q → B) : (ExteriorAlgebra.ιMulti K q fun j => D k K (w j : K)) ∈ omB k K B q := by sorry

alias «GlobalTheory».«PD».«ιMulti_D_mem_omB_regForms» := P2M_GlobalTheory_PD__Multi_D_mem_omB_regForms_d06c512f0eae
