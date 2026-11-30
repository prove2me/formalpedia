-- Prove2me | Theorems.hex_4a.hex_53.Thm_GlobalTheory_ModuLR_isOpenEmbedding_jS
-- name    : GlobalTheory.ModuLR.isOpenEmbedding_jS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:59.205678+00:00
-- url     : https://prove2.me/theorems/4a53c408-58a3-56c3-a2fe-5277253fb66b
-- title:
--   Modu LR: is Open Embedding j S
-- statement:
--   The Modu LR construction uses the is Open Embedding j S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart.lean#L75-L79

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_50.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart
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
noncomputable section
open GlobalTheory GlobalTheory.ModuLR
open Filter
open scoped RestrictedProduct
variable (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem GlobalTheory.ModuLR.isOpenEmbedding_jS : IsOpenEmbedding (jS F S) := by sorry
