-- Prove2me | Theorems.hex_97.hex_57.Thm_GlobalTheory_TailBound_abs_kap_block_le
-- name    : GlobalTheory.TailBound.abs_kap_block_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:08.793149+00:00
-- url     : https://prove2.me/theorems/97578008-b051-5bba-9626-10da980f2b9f
-- title:
--   Tail Bound: abs kap block le
-- statement:
--   The Tail Bound construction uses the abs kap block le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L84-L94

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.TailBound.abs_kap_block_le (u : ι → Fin N → ℝ) (k m : ℕ) (hm : 1 ≤ m) (τ' : ι) (S T : Finset (Fin N))
    (hT : T = S ∨ T = Sᶜ) (Q : MvPolynomial (ι × Fin N) ℝ) (M : ℝ)
    (hM : ∀ i ∈ S, |kap u k (X (τ', i) ^ m) Q| ≤ M) :
    |kap u k (∑ i ∈ T, X (τ', i) ^ m) Q| ≤ S.card * M := by sorry
