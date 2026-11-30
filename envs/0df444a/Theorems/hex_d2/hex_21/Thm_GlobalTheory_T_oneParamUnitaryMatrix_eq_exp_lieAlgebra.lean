-- Prove2me | Theorems.hex_d2.hex_21.Thm_GlobalTheory_T_oneParamUnitaryMatrix_eq_exp_lieAlgebra
-- name    : GlobalTheory.T.oneParamUnitaryMatrix_eq_exp_lieAlgebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:46:06.344405+00:00
-- url     : https://prove2.me/theorems/d221cbef-4ab1-5eff-a453-38e0bd0caefd
-- title:
--   T: one Param Unitary Matrix eq exp lie Algebra
-- statement:
--   The T construction uses the one Param Unitary Matrix eq exp lie Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamUnitaryMatrixEqExpLieAlgebraStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamUnitaryMatrixEqExpLieAlgebraStatement.lean#L10-L11

import Mathlib
import Definitions.hex_24.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebra
import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_eb.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.oneParamUnitaryMatrix_eq_exp_lieAlgebra : ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (u : ℝ → Matrix (Fin n) (Fin n) ℂ), Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ Formalism.QuantumDeterminants.UH G) → ∃ Y ∈ GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU G, ∀ t : ℝ, u t = NormedSpace.exp (t • Y) := by sorry
