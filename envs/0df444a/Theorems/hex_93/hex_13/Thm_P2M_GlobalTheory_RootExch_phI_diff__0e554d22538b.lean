-- Prove2me | Theorems.hex_93.hex_13.Thm_P2M_GlobalTheory_RootExch_phI_diff__0e554d22538b
-- name    : P2M_GlobalTheory_RootExch_phI_diff__0e554d22538b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:46:02.146495+00:00
-- url     : https://prove2.me/theorems/93130a0f-6087-404b-8f01-3c1c41df1699
-- title:
--   P2 M Global Theory Root Exch ph I diff  0e554d22538b: P2 M Global Theory Root Exch ph I diff  0e554d22538b
-- statement:
--   The P2 M Global Theory Root Exch ph I diff  0e554d22538b construction uses the P2 M Global Theory Root Exch ph I diff  0e554d22538b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L304-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L304-L307

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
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
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {k s i : ℕ}

theorem P2M_GlobalTheory_RootExch_phI_diff__0e554d22538b (h1 : 1 ≤ i) (hs : i ≤ s) {p : Fin N} (hp : (p : ℕ) = i - 1) (a b : Fin N) :
    (phI k s i a b ∧ ¬ phI k s (i - 1) a b) ↔ (a = p ∧ IsW k s b) := by sorry

alias «GlobalTheory».«RootExch».«phI_diff₁» := P2M_GlobalTheory_RootExch_phI_diff__0e554d22538b
