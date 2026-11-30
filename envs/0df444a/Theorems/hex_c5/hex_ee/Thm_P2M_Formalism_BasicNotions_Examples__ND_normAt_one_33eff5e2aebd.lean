-- Prove2me | Theorems.hex_c5.hex_ee.Thm_P2M_Formalism_BasicNotions_Examples__ND_normAt_one_33eff5e2aebd
-- name    : P2M_Formalism_BasicNotions_Examples__ND_normAt_one_33eff5e2aebd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:21.91417+00:00
-- url     : https://prove2.me/theorems/c5eec288-5cc4-4b83-b06c-259d51d62343
-- title:
--   P2 M Formalism Basic Notions Examples  ND norm At one 33eff5e2aebd: P2 M Formalism Basic Notions Examples  ND norm At one 33eff5e2aebd
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND norm At one 33eff5e2aebd construction uses the P2 M Formalism Basic Notions Examples  ND norm At one 33eff5e2aebd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L117-L121

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (K : Type) [Field K] [NumberField K] [StarRing K]
variable {K} (σ : K →+* ℂ)

theorem P2M_Formalism_BasicNotions_Examples__ND_normAt_one_33eff5e2aebd (x : Fin 1 → K) :
    Formalism.HermitianLatticesTheory.normAt (oneHLat K).b (oneHLat K).X (InfinitePlace.mk σ) x = ‖σ (x 0)‖ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«normAt_one» := P2M_Formalism_BasicNotions_Examples__ND_normAt_one_33eff5e2aebd
