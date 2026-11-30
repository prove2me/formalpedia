-- Prove2me | Theorems.hex_8c.hex_f8.Thm_GlobalTheory_GLq_LabelModel_chain
-- name    : GlobalTheory.GLq.LabelModel.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:15:59.61931+00:00
-- url     : https://prove2.me/theorems/8cf8e5bc-499a-5ef8-992e-8af8fb293575
-- title:
--   Label Model: chain
-- statement:
--   The Label Model construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L37-L50

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]

theorem GlobalTheory.GLq.LabelModel.chain : ∃ z : ℕ → Formalism.CyclotomicNorms.Fbar g, ∀ n, IsPrimitiveRoot (z n) (g ^ n.factorial - 1) ∧
    z (n+1) ^ ((g ^ (n+1).factorial - 1) / (g ^ n.factorial - 1)) = z n := by sorry
