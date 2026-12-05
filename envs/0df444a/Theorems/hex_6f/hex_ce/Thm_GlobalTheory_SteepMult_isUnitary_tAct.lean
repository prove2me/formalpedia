-- Prove2me | Theorems.hex_6f.hex_ce.Thm_GlobalTheory_SteepMult_isUnitary_tAct
-- name    : GlobalTheory.SteepMult.isUnitary_tAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:28:06.989639+00:00
-- url     : https://prove2.me/theorems/6fcefe2d-7220-52c3-b2ad-2415def8d861
-- title:
--   Steep Mult: is Unitary t Act
-- statement:
--   The Steep Mult construction uses the is Unitary t Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryTAct.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryTAct.lean#L28-L45

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult

theorem GlobalTheory.SteepMult.isUnitary_tAct (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (h : IsUnitary actW B) : IsUnitary (tAct k actW) (formT k B) := by sorry
