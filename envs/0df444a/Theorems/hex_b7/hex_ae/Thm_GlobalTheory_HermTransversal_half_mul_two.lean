-- Prove2me | Theorems.hex_b7.hex_ae.Thm_GlobalTheory_HermTransversal_half_mul_two
-- name    : GlobalTheory.HermTransversal.half_mul_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:24:16.602378+00:00
-- url     : https://prove2.me/theorems/b7aecb37-139e-5fb7-a1fa-1d72b0557b06
-- title:
--   Herm Transversal: half mul two
-- statement:
--   The Herm Transversal construction uses the half mul two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHermIsUnitGeneric.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHermIsUnitGeneric.lean#L152-L155

import Mathlib
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GramMatrixAdjoint
import Definitions.hex_de.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalIdempotentsOfSumMulEqOneStatement
import Definitions.hex_d6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHermitianDetNeZeroTwoStatement
import Definitions.hex_92.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixFieldStableRangeOneDetNeZeroStatement
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ExistsBaseRingOfConjugationFixedTensor
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_56.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHermIsUnitGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HermTransversal

theorem GlobalTheory.HermTransversal.half_mul_two {F A : Type} [Field F] [CharZero F] [CommRing A] [Algebra F A] :
    algebraMap F A (1 / 2) * 2 = 1 := by sorry
