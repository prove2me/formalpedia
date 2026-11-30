-- Prove2me | Theorems.hex_bf.hex_9c.Thm_GlobalTheory_PD_smul_mem_omB_regForms
-- name    : GlobalTheory.PD.smul_mem_omB_regForms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:26.274547+00:00
-- url     : https://prove2.me/theorems/bf9c435c-ba9c-5072-97e5-a69149ea2341
-- title:
--   PD: smul mem om B reg Forms
-- statement:
--   The PD construction uses the smul mem om B reg Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraEqRangeExteriorPower.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraEqRangeExteriorPower.lean#L12-L22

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

theorem GlobalTheory.PD.smul_mem_omB_regForms {k K : Type} [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) (q : ℕ)
    {b : K} (hb : b ∈ B) {y : DR k K} (hy : y ∈ omB k K B q) : b • y ∈ omB k K B q := by sorry
