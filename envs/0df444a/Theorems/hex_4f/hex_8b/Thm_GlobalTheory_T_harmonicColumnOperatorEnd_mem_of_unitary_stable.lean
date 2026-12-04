-- Prove2me | Theorems.hex_4f.hex_8b.Thm_GlobalTheory_T_harmonicColumnOperatorEnd_mem_of_unitary_stable
-- name    : GlobalTheory.T.harmonicColumnOperatorEnd_mem_of_unitary_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:25:41.502455+00:00
-- url     : https://prove2.me/theorems/4f8b241e-2e72-4385-9908-21ae9abd2fc8
-- title:
--   T: harmonic Column Operator End mem of unitary stable
-- statement:
--   The T construction uses the harmonic Column Operator End mem of unitary stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_38.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harmonicColumnOperatorEnd_mem_of_unitary_stable : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p q n : ℕ} (W : Submodule ℂ (GlobalTheory.Harm.Poly ℂ ι p q (Fin n))), (∀ g : ι → GL (Fin n) ℂ, (∀ t, (g t : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) → ∀ w ∈ W, GlobalTheory.Harm.colActHom g w ∈ W) → ∀ (t : ι) (k l : Fin n), ∀ w ∈ W, GlobalTheory.Harm.colLie ℂ p q t k l w ∈ W := by sorry
