-- Prove2me | Theorems.hex_d6.hex_5d.Thm_GlobalTheory_WeylCellRankOne_swap_lt
-- name    : GlobalTheory.WeylCellRankOne.swap_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:14.668461+00:00
-- url     : https://prove2.me/theorems/d65def04-abcc-5219-9062-6eb0e39127f3
-- title:
--   Weyl Cell Rank One: swap lt
-- statement:
--   The Weyl Cell Rank One construction uses the swap lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L36-L43

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_2b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.WeylCellRankOne
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.WeylCellRankOne.swap_lt {a b p q : Fin n} (hab : b.val = a.val + 1) (hpq : p < q) (hne : ¬ (p = a ∧ q = b)) :
    Equiv.swap a b p < Equiv.swap a b q := by sorry
