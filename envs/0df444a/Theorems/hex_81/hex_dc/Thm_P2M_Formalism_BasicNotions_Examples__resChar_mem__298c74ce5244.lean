-- Prove2me | Theorems.hex_81.hex_dc.Thm_P2M_Formalism_BasicNotions_Examples__resChar_mem__298c74ce5244
-- name    : P2M_Formalism_BasicNotions_Examples__resChar_mem__298c74ce5244
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:30:27.420036+00:00
-- url     : https://prove2.me/theorems/81dc0c27-d8e4-5272-86d7-91aea88fcce7
-- title:
--   P2 M Formalism Basic Notions Examples  res Char mem  298c74ce5244: P2 M Formalism Basic Notions Examples  res Char mem  298c74ce5244
-- statement:
--   The P2 M Formalism Basic Notions Examples  res Char mem  298c74ce5244 construction uses the P2 M Formalism Basic Notions Examples  res Char mem  298c74ce5244 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L36-L50

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__resChar_mem__298c74ce5244 (D : D7) (w : D.what₂.places.Pl) :
    ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«resChar_mem'» := P2M_Formalism_BasicNotions_Examples__resChar_mem__298c74ce5244
