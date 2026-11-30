-- Prove2me | Theorems.hex_d7.hex_87.Thm_GlobalTheory_PD_smul_mem_omB
-- name    : GlobalTheory.PD.smul_mem_omB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:11.49346+00:00
-- url     : https://prove2.me/theorems/d787d7ba-5739-5532-ba57-896c6482d1d1
-- title:
--   PD: smul mem om B
-- statement:
--   The PD construction uses the smul mem om B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraClosureProperties.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraClosureProperties.lean#L77-L85

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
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
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K}

theorem GlobalTheory.PD.smul_mem_omB (B : Subalgebra k K) (p : ℕ) (c : K) (hc : c ∈ B) (a : DR k K)
    (ha : a ∈ omB k K B p) : c • a ∈ omB k K B p := by sorry
