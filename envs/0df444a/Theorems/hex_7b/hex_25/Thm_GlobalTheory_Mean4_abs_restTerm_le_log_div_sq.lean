-- Prove2me | Theorems.hex_7b.hex_25.Thm_GlobalTheory_Mean4_abs_restTerm_le_log_div_sq
-- name    : GlobalTheory.Mean4.abs_restTerm_le_log_div_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:27.423807+00:00
-- url     : https://prove2.me/theorems/7b2525b0-aa17-50c5-a9a4-02a79acc9360
-- title:
--   Mean4: abs rest Term le log div sq
-- statement:
--   The Mean4 construction uses the abs rest Term le log div sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderSumConverges.lean#L38-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderSumConverges.lean#L38-L63

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescriptionStatement
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConverges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.abs_restTerm_le_log_div_sq {D : D7} (Y : ShimX D.what₂.Tau) (Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N) :
    ∃ C : ℝ, ∀ p : ℕ, 2 ≤ p → |restTerm Y p Q| ≤ C * (Real.log p * ((p : ℝ) ^ 2)⁻¹) := by sorry
