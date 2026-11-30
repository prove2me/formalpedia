-- Prove2me | Theorems.hex_6d.hex_7b.Thm_GlobalTheory_TailBound_kap_C_mul
-- name    : GlobalTheory.TailBound.kap_C_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:01.721913+00:00
-- url     : https://prove2.me/theorems/6d7b203e-9f17-539b-b8c9-4dc20e3294fc
-- title:
--   Tail Bound: kap C mul
-- statement:
--   The Tail Bound construction uses the kap C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L70-L73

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

theorem GlobalTheory.TailBound.kap_C_mul (u : ι → Fin N → ℝ) (k : ℕ) (c : ℝ) (γ Q : MvPolynomial (ι × Fin N) ℝ) :
    kap u k (C c * γ) Q = c * kap u k γ Q := by sorry
