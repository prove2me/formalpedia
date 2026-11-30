-- Prove2me | Theorems.hex_b6.hex_f6.Thm_GlobalTheory_TailBound_big_b0_lower_bound
-- name    : GlobalTheory.TailBound.big_b0_lower_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:27.241337+00:00
-- url     : https://prove2.me/theorems/b6f69bf6-9146-5713-b8e4-30e0e2e51e95
-- title:
--   Tail Bound: big b0 lower bound
-- statement:
--   The Tail Bound construction uses the big b0 lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L186-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L186-L200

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
open Classical
variable {D : D7} (Y : ShimX D.what₂.Tau)

theorem GlobalTheory.TailBound.big_b0_lower_bound (u : D.what₂.Tau → Fin Y.N → ℝ) (g : ℝ) (hg : 0 < g) :
    0 ≤ supAbs Y u / g ∧ 8 * (Y.N : ℝ) * (1 + supAbs Y u / g) ≤ bigB0 Y u g := by sorry
