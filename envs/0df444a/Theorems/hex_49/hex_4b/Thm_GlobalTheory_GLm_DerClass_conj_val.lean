-- Prove2me | Theorems.hex_49.hex_4b.Thm_GlobalTheory_GLm_DerClass_conj_val
-- name    : GlobalTheory.GLm.DerClass.conj_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:13:59.01609+00:00
-- url     : https://prove2.me/theorems/494bb7b0-9110-57a7-862f-0b45424c2ae2
-- title:
--   Der Class: conj val
-- statement:
--   The Der Class construction uses the conj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivative.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivative.lean#L108-L113

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_9a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.DerClass
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem GlobalTheory.GLm.DerClass.conj_val (y : Gn g a) (x : Gn g (a + b)) {A : Mt g a} {B : Matrix (Fin a) (Fin b) (ZMod g)}
    {C : Matrix (Fin b) (Fin a) (ZMod g)} {D : Mt g b} (hx : x.val = blocks A B C D) :
    (dg b y * x * (dg b y)⁻¹).val = blocks (y.val * A * (y⁻¹).val) (y.val * B) (C * (y⁻¹).val) D := by sorry
