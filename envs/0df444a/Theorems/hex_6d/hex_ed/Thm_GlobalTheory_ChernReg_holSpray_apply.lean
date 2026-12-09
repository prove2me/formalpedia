-- Prove2me | Theorems.hex_6d.hex_ed.Thm_GlobalTheory_ChernReg_holSpray_apply
-- name    : GlobalTheory.ChernReg.holSpray_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:12:15.689615+00:00
-- url     : https://prove2.me/theorems/6ded2d95-f02c-5ae8-abac-9cfca6df602a
-- title:
--   Chern Reg: hol Spray apply
-- statement:
--   The Chern Reg construction uses the hol Spray apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolSprayApply.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolSprayApply.lean#L17-L18

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.ChernReg.holSpray_apply (b : V d → Matrix (Fin d) (Fin d) ℂ) (f : V d × V d → E) (q : V d × V d) :
    holSpray b f q = GlobalTheory.del f q (q.2, -christoffel b q.1 q.2) := by sorry
