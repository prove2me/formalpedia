-- Prove2me | Theorems.hex_9b.hex_91.Thm_GlobalTheory_T_isOpenEmbedding_pairOfTuplesToTupleOfPairs
-- name    : GlobalTheory.T.isOpenEmbedding_pairOfTuplesToTupleOfPairs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:14.320048+00:00
-- url     : https://prove2.me/theorems/9b91c19b-787d-55d3-bef6-7fe5b012570e
-- title:
--   T: is Open Embedding pair Of Tuples To Tuple Of Pairs
-- statement:
--   The T construction uses the is Open Embedding pair Of Tuples To Tuple Of Pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingPairOfTuplesToTupleOfPairsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingPairOfTuplesToTupleOfPairsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingPairOfTuplesToTupleOfPairs
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_43.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingPairOfTuplesToTupleOfPairsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isOpenEmbedding_pairOfTuplesToTupleOfPairs : ∀ (κ X Y : Type) [Fintype κ] [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y], IsOpenEmbedding (zipHom κ X Y) := by sorry
