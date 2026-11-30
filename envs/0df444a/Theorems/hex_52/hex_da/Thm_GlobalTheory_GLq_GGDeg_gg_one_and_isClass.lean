-- Prove2me | Theorems.hex_52.hex_da.Thm_GlobalTheory_GLq_GGDeg_gg_one_and_isClass
-- name    : GlobalTheory.GLq.GGDeg.gg_one_and_isClass
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:02:08.808686+00:00
-- url     : https://prove2.me/theorems/52da5ec9-58d6-5564-94d9-835f3be07c97
-- title:
--   GGDeg: gg one and is Class
-- statement:
--   The GGDeg construction uses the gg one and is Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L77-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L77-L102

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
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
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GGDeg
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GGDeg.gg_one_and_isClass : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (n : ℕ),
    gg ψ n 1 = ∏ i ∈ Finset.Icc 1 n, ((g : ℂ) ^ i - 1) ∧ IsClass (gg ψ n) := by sorry
