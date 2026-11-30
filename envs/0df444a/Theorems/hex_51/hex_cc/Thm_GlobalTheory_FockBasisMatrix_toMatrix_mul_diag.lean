-- Prove2me | Theorems.hex_51.hex_cc.Thm_GlobalTheory_FockBasisMatrix_toMatrix_mul_diag
-- name    : GlobalTheory.FockBasisMatrix.toMatrix_mul_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:57.842648+00:00
-- url     : https://prove2.me/theorems/51cc605b-b960-5d7f-9ed5-633ec672e9ff
-- title:
--   Fock Basis Matrix: to Matrix mul diag
-- statement:
--   The Fock Basis Matrix construction uses the to Matrix mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FrameBasisMatrixOrthogonalProperties.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FrameBasisMatrixOrthogonalProperties.lean#L48-L54

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockBasisMatrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.FockBasisMatrix.toMatrix_mul_diag (S : HSpace E) (b : Module.Basis (Fin S.rank) E S.V) (s : Module.End E S.V)
    (c : Fin S.rank → E) (hs : ∀ i, s (b i) = c i • b i) :
    LinearMap.toMatrix S.frame S.frame s * S.frame.toMatrix b = S.frame.toMatrix b * Matrix.diagonal c := by sorry
