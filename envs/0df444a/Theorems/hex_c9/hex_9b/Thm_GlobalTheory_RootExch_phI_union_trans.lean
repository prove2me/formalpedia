-- Prove2me | Theorems.hex_c9.hex_9b.Thm_GlobalTheory_RootExch_phI_union_trans
-- name    : GlobalTheory.RootExch.phI_union_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:23:08.150074+00:00
-- url     : https://prove2.me/theorems/c99bd809-7379-5f72-9306-d4ec0d089803
-- title:
--   Root Exch: ph I union trans
-- statement:
--   The Root Exch construction uses the ph I union trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L298-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L298-L302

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

theorem GlobalTheory.RootExch.phI_union_trans (h1 : 1 ≤ i) (hs : i ≤ s) (a b c : Fin N) (h : (phI k s i a b ∨ phI k s (i - 1) a b))
    (h' : (phI k s i b c ∨ phI k s (i - 1) b c)) : (phI k s i a c ∨ phI k s (i - 1) a c) := by sorry
