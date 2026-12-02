-- Prove2me | Theorems.hex_a6.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_quotient_dvr_basis
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_quotient_dvr_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:45:02.537159+00:00
-- url     : https://prove2.me/theorems/a65a97a5-2b28-5906-85d2-61acdd2b89c0
-- title:
--   Local Lattice Bases: length quotient dvr basis
-- statement:
--   The Local Lattice Bases construction uses the length quotient dvr basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L584-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L584-L612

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_quotient_dvr_basis (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ)
    {M : Type} [AddCommGroup M] [Module R M] {ι : Type} [Fintype ι] (b : Module.Basis ι R M) (a : ι → ℕ) :
    Module.length R (M ⧸ Submodule.span R (Set.range fun i => ϖ ^ a i • b i)) = ((∑ i, a i : ℕ) : ℕ∞) := by sorry
