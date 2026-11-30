-- Prove2me | Theorems.hex_9f.hex_c3.Thm_GlobalTheory_ModuLR_zipHom_isOpenEmbedding
-- name    : GlobalTheory.ModuLR.zipHom_isOpenEmbedding
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:29:20.927835+00:00
-- url     : https://prove2.me/theorems/9fc307f2-675c-5a3e-a00c-494bc1a49e89
-- title:
--   Modu LR: zip Hom is Open Embedding
-- statement:
--   The Modu LR construction uses the zip Hom is Open Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingPairOfTuplesToTupleOfPairs.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingPairOfTuplesToTupleOfPairs.lean#L9-L22

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_30.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingPairOfTuplesToTupleOfPairs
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
open GlobalTheory GlobalTheory.ModuLR

theorem GlobalTheory.ModuLR.zipHom_isOpenEmbedding : ∀ (κ X Y : Type) [Fintype κ] [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Y] [TopologicalSpace Y], IsOpenEmbedding (zipHom κ X Y) := by sorry
