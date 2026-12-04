-- Prove2me | Theorems.hex_9e.hex_78.Thm_GlobalTheory_KFixIrr_degLE_mono
-- name    : GlobalTheory.KFixIrr.degLE_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:44.39643+00:00
-- url     : https://prove2.me/theorems/9e78350b-f5df-593c-9a41-af5570160a6c
-- title:
--   KFix Irr: deg LE mono
-- statement:
--   The KFix Irr construction uses the deg LE mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemDegLE.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemDegLE.lean#L28-L29

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr
variable (ι : Type) [Fintype ι] (P Q R S : ℕ)
variable {ι P Q R S}

theorem GlobalTheory.KFixIrr.degLE_mono : Monotone (degLE ι P Q R S) := by sorry
