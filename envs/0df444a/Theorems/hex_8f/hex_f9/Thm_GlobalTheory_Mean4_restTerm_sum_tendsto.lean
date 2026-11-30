-- Prove2me | Theorems.hex_8f.hex_f9.Thm_GlobalTheory_Mean4_restTerm_sum_tendsto
-- name    : GlobalTheory.Mean4.restTerm_sum_tendsto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:44:23.543445+00:00
-- url     : https://prove2.me/theorems/8ff984f5-444d-5bd8-8647-9d4d34b58bd3
-- title:
--   Mean4: rest Term sum tendsto
-- statement:
--   The Mean4 construction uses the rest Term sum tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderSumConverges.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderSumConverges.lean#L65-L80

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

theorem GlobalTheory.Mean4.restTerm_sum_tendsto : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (B₀ : ℝ) (Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N), 0 ≤ B₀ → ∃ L : ℝ, Tendsto (fun B : ℕ => ∑ p ∈ newPrimes Y B₀ B, restTerm Y p Q) atTop (𝓝 L) := by sorry
