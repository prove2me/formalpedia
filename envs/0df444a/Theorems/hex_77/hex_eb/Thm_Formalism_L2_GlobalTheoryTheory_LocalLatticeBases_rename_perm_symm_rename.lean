-- Prove2me | Theorems.hex_77.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rename_perm_symm_rename
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rename_perm_symm_rename
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:45:00.601166+00:00
-- url     : https://prove2.me/theorems/77ebc57c-135e-5951-8839-5f1a2840f194
-- title:
--   Local Lattice Bases: rename perm symm rename
-- statement:
--   The Local Lattice Bases construction uses the rename perm symm rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L359-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L359-L366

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
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rename_perm_symm_rename (σ : Equiv.Perm (Fin r)) (f : MvPolynomial (Fin r × Fin n) ℤ) :
    MvPolynomial.rename (t2wE σ.symm) (MvPolynomial.rename (t2wE σ) f) = f := by sorry
