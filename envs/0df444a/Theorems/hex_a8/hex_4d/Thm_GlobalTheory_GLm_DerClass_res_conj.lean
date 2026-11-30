-- Prove2me | Theorems.hex_a8.hex_4d.Thm_GlobalTheory_GLm_DerClass_res_conj
-- name    : GlobalTheory.GLm.DerClass.res_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:30:11.128568+00:00
-- url     : https://prove2.me/theorems/a84ddc30-7aa6-5927-aa5c-9485f51d4044
-- title:
--   Der Class: res conj
-- statement:
--   The Der Class construction uses the res conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivative.lean#L115-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivative.lean#L115-L142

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

theorem GlobalTheory.GLm.DerClass.res_conj (hb : 0 < b) {F : Gn g (a + b) → ℂ} (hF : IsMirClass F) (h y : Gn g a) (u : Gn g b)
    (hu : IsUniUp (u : Mt g b)) : res a b F (y * h * y⁻¹) u = res a b F h u := by sorry
