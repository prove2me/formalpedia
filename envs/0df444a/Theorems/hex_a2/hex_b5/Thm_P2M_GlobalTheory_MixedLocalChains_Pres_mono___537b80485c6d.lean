-- Prove2me | Theorems.hex_a2.hex_b5.Thm_P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d
-- name    : P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:23:53.415346+00:00
-- url     : https://prove2.me/theorems/a2b53bcb-21ac-535c-bdbf-9faa8e2cad82
-- title:
--   P2 M Global Theory Mixed Local Chains Pres mono   537b80485c6d: P2 M Global Theory Mixed Local Chains Pres mono   537b80485c6d
-- statement:
--   The P2 M Global Theory Mixed Local Chains Pres mono   537b80485c6d construction uses the P2 M Global Theory Mixed Local Chains Pres mono   537b80485c6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationMapMono.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationMapMono.lean#L34-L37

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.QCoh GlobalTheory.VB GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains

theorem P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B : GlobalTheory.Vert.Model O) (P : Pres B), Mono P.ψ := by sorry

alias «GlobalTheory».«MixedLocalChains».«Pres».«mono_ψ» := P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d
