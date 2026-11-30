-- Prove2me | Theorems.hex_a5.hex_b1.Thm_GlobalTheory_TailBound_kap_sum
-- name    : GlobalTheory.TailBound.kap_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:37:52.508304+00:00
-- url     : https://prove2.me/theorems/a5b1df03-9c18-482c-92c2-48b7876b93a5
-- title:
--   Tail Bound: kap sum
-- statement:
--   The Tail Bound construction uses the kap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L64-L68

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

theorem GlobalTheory.TailBound.kap_sum (u : ι → Fin N → ℝ) (k : ℕ) (S : Finset (Fin N))
    (γ : Fin N → MvPolynomial (ι × Fin N) ℝ) (Q : MvPolynomial (ι × Fin N) ℝ) :
    kap u k (∑ i ∈ S, γ i) Q = ∑ i ∈ S, kap u k (γ i) Q := by sorry
