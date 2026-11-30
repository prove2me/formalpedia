-- Prove2me | Theorems.hex_6c.hex_bf.Thm_GlobalTheory_HilbTensorUnitary_isURep_rows
-- name    : GlobalTheory.HilbTensorUnitary.isURep_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:45.350107+00:00
-- url     : https://prove2.me/theorems/6cbfddb5-3b2b-5f15-8113-d55feb26270c
-- title:
--   Hilb Tensor Unitary: is URep rows
-- statement:
--   The Hilb Tensor Unitary construction uses the is URep rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsURepTensor.lean#L95-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsURepTensor.lean#L95-L108

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Definitions.hex_35.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HilbTensorUnitary
open GlobalTheory.HilbTensorRep

theorem GlobalTheory.HilbTensorUnitary.isURep_rows :
    ∀ B : RowsAut, (∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v)) → IsURep B.σs := by sorry
