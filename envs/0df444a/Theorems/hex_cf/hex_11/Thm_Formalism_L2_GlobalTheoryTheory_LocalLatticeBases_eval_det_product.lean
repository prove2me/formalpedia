-- Prove2me | Theorems.hex_cf.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_eval_det_product
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.eval_det_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:45:00.381574+00:00
-- url     : https://prove2.me/theorems/cf114b2f-bc02-5aaa-81fc-c240cffa4e13
-- title:
--   Local Lattice Bases: eval det product
-- statement:
--   The Local Lattice Bases construction uses the eval det product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L852-L860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L852-L860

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
open Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.eval_det_product (pt : ι × Fin n × Fin n → ℂ) :
    MvPolynomial.eval pt (t2wDet (ι := ι) (n := n)) = ∏ τ : ι, (Matrix.of fun a b : Fin n => pt (τ, a, b)).det := by sorry
