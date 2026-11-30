-- Prove2me | Theorems.hex_a7.hex_ce.Thm_GlobalTheory_GLm_FirstPattern_tr_first_pattern
-- name    : GlobalTheory.GLm.FirstPattern.tr_first_pattern
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:51:31.762092+00:00
-- url     : https://prove2.me/theorems/a7ce4b59-b3c0-5b69-85a6-c44f2dd88816
-- title:
--   First Pattern: tr first pattern
-- statement:
--   The First Pattern construction uses the tr first pattern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L108-L121

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_c2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjRenumber
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.FirstPattern

theorem GlobalTheory.GLm.FirstPattern.tr_first_pattern : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (N k s : ℕ), N = k + 2 * s + 1 →
    ∀ χ : Gn g N → ℂ, IsClass χ → tr (ePat g N (phI k s 0) (eeI k s) ψ) χ = tr (eJ' g N k ψ) χ := by sorry
