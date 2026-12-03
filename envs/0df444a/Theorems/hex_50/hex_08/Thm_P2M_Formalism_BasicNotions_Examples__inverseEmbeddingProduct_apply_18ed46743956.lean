-- Prove2me | Theorems.hex_50.hex_08.Thm_P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_apply_18ed46743956
-- name    : P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_apply_18ed46743956
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:43.813311+00:00
-- url     : https://prove2.me/theorems/5008f519-3ad3-51f6-8779-34b72e841243
-- title:
--   P2 M Formalism Basic Notions Examples  inverse Embedding Product apply 18ed46743956: P2 M Formalism Basic Notions Examples  inverse Embedding Product apply 18ed46743956
-- statement:
--   The P2 M Formalism Basic Notions Examples  inverse Embedding Product apply 18ed46743956 construction uses the P2 M Formalism Basic Notions Examples  inverse Embedding Product apply 18ed46743956 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L71-L72

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Tau : Type} [Fintype Tau] (emb : Tau → (E →+* ℂ))

theorem P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_apply_18ed46743956 (z : unitary E) : ((inverseEmbeddingProduct emb z : ℂˣ) : ℂ) = ∏ τ : Tau, (emb τ (z : E))⁻¹ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«inverseEmbeddingProduct_apply» := P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_apply_18ed46743956
