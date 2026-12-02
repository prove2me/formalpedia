-- Prove2me | Theorems.hex_b5.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_row_action_diagonal_homogeneous
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.row_action_diagonal_homogeneous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:44:58.740596+00:00
-- url     : https://prove2.me/theorems/b53a4d86-e00d-5575-aa25-6d98b2525372
-- title:
--   Local Lattice Bases: row action diagonal homogeneous
-- statement:
--   The Local Lattice Bases construction uses the row action diagonal homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L556-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L556-L578

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (R : Type) [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.row_action_diagonal_homogeneous (d : Fin r → R) (f : MvPolynomial (Fin r × Fin n) R) (μ : Fin r → ℕ)
    (hf : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n) f μ) :
    Formalism.GradedWeylDivisibility.rowAct R (Matrix.diagonal d) f = (∏ a, d a ^ μ a) • f := by sorry
