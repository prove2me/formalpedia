-- Prove2me | Theorems.hex_c9.hex_c0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eE_jE_e6c2857de6e9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eE_jE_e6c2857de6e9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:15.468775+00:00
-- url     : https://prove2.me/theorems/c9c0efa7-fccc-5ecb-9d49-6a435d0ea0a2
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e E j E e6c2857de6e9: P2 M Formalism Basic Notions Examples  NZ e E j E e6c2857de6e9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e E j E e6c2857de6e9 construction uses the P2 M Formalism Basic Notions Examples  NZ e E j E e6c2857de6e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L32-L32

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (ι : Type) [Fintype ι] [DecidableEq ι]
variable {ι} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (σ : LL →+* ℂ)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eE_jE_e6c2857de6e9 (x : ι → LL) : eE ι (jE σ x) = slK σ x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eE_jE» := P2M_Formalism_BasicNotions_Examples__NZ_eE_jE_e6c2857de6e9
