-- Prove2me | Theorems.hex_88.hex_7b.Thm_GlobalTheory_FlagFormDeg_superFact_ne_zero
-- name    : GlobalTheory.FlagFormDeg.superFact_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:30.863444+00:00
-- url     : https://prove2.me/theorems/887b39ad-0a1b-5081-8102-c8adf65bd0d2
-- title:
--   Flag Form Deg: super Fact ne zero
-- statement:
--   The Flag Form Deg construction uses the super Fact ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L231-L233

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

theorem GlobalTheory.FlagFormDeg.superFact_ne_zero (N : ℕ) : (superFact N : ℝ) ≠ 0 := by sorry
