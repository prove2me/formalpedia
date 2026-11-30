-- Prove2me | Theorems.hex_5c.hex_b3.Thm_GlobalTheory_Div_KerFil_diffGen_ne_zero
-- name    : GlobalTheory.Div.KerFil.diffGen_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:43.198611+00:00
-- url     : https://prove2.me/theorems/5cb3081c-c02b-4e63-a388-4112c68e5e5a
-- title:
--   Ker Fil: diff Gen ne zero
-- statement:
--   The Ker Fil construction uses the diff Gen ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SingleMemOfMem.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SingleMemOfMem.lean#L48-L52

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleMemOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.KerFil
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}

theorem GlobalTheory.Div.KerFil.diffGen_ne_zero {S : Type} [Fintype S] [DecidableEq S] (a : S → w.valuationSubring)
    (ha : Function.Injective a) (τ : S) : diffGen a τ ≠ 0 := by sorry
