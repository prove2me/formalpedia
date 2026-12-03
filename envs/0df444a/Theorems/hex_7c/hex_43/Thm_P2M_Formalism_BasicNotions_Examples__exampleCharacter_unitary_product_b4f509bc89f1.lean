-- Prove2me | Theorems.hex_7c.hex_43.Thm_P2M_Formalism_BasicNotions_Examples__exampleCharacter_unitary_product_b4f509bc89f1
-- name    : P2M_Formalism_BasicNotions_Examples__exampleCharacter_unitary_product_b4f509bc89f1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:45.467201+00:00
-- url     : https://prove2.me/theorems/7c4304b5-940f-543c-afb9-24a844b9c1b2
-- title:
--   P2 M Formalism Basic Notions Examples  example Character unitary product b4f509bc89f1: P2 M Formalism Basic Notions Examples  example Character unitary product b4f509bc89f1
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Character unitary product b4f509bc89f1 construction uses the P2 M Formalism Basic Notions Examples  example Character unitary product b4f509bc89f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L182-L187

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
variable {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__exampleCharacter_unitary_product_b4f509bc89f1 : letI := H.cmStar; ∀ z : unitary H.E,
    (((MonoidHom.id ℂˣ) (exampleInverseEmbeddingProduct H eTau z) : ℂˣ) : ℂ) =
      ∏ τ : Tau, (H.emb ((eTau τ : R.Psi) : R.GG) (z : H.E))⁻¹ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exampleCharacter_unitary_product» := P2M_Formalism_BasicNotions_Examples__exampleCharacter_unitary_product_b4f509bc89f1
