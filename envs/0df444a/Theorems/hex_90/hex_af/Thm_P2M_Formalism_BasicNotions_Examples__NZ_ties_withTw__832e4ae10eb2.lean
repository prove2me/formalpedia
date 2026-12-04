-- Prove2me | Theorems.hex_90.hex_af.Thm_P2M_Formalism_BasicNotions_Examples__NZ_ties_withTw__832e4ae10eb2
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_ties_withTw__832e4ae10eb2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:28.650498+00:00
-- url     : https://prove2.me/theorems/90af3e57-00a1-5e14-983f-2dd04c4e5c10
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ties with Tw  832e4ae10eb2: P2 M Formalism Basic Notions Examples  NZ ties with Tw  832e4ae10eb2
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ties with Tw  832e4ae10eb2 construction uses the P2 M Formalism Basic Notions Examples  NZ ties with Tw  832e4ae10eb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowY.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowY.lean#L10-L22

import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX
import Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_98.hex_cc.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂

theorem P2M_Formalism_BasicNotions_Examples__NZ_ties_withTw__832e4ae10eb2 (D : D7) (W : TwGap D) (hcd : D.s.cdScale = CD.cdScaleOf D.cd) (hds : dsigTie D)
    (hbu : Rows.BuDefQ D.what₂) (hgood : ∀ σ, D.nd.goodRow σ)
    (hocc : ∀ π, (∃ σ, D.what₂.ft σ = π) ∨ ∃ σ, D.what₂.ft0 σ = π)
    (hgal : IsGalois ℚ ↥D.LL0 := by exact Formalism.BasicNotions.Examples₂.galTop _ rfl) : Ties (withTw D W) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«ties_withTw'» := P2M_Formalism_BasicNotions_Examples__NZ_ties_withTw__832e4ae10eb2
