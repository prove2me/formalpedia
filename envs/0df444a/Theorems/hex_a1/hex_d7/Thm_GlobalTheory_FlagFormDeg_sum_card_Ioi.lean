-- Prove2me | Theorems.hex_a1.hex_d7.Thm_GlobalTheory_FlagFormDeg_sum_card_Ioi
-- name    : GlobalTheory.FlagFormDeg.sum_card_Ioi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:26.917358+00:00
-- url     : https://prove2.me/theorems/a1d77ce4-92b8-587d-bf2a-bbb6d80b1d21
-- title:
--   Flag Form Deg: sum card Ioi
-- statement:
--   The Flag Form Deg construction uses the sum card Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L170-L172

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagFormDeg.sum_card_Ioi (N : ℕ) : ∑ a : Fin N, (Finset.Ioi a).card = N * (N - 1) / 2 := by sorry
