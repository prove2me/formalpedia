-- Prove2me | Theorems.hex_5d.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__NZ_norm_jE_070047b376f7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_norm_jE_070047b376f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:47.298403+00:00
-- url     : https://prove2.me/theorems/5d50820e-2142-53e0-9a6d-01960f643ffa
-- title:
--   P2 M Formalism Basic Notions Examples  NZ norm j E 070047b376f7: P2 M Formalism Basic Notions Examples  NZ norm j E 070047b376f7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ norm j E 070047b376f7 construction uses the P2 M Formalism Basic Notions Examples  NZ norm j E 070047b376f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L45-L51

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_norm_jE_070047b376f7 (x : ι → LL) :
    Formalism.HermitianLatticesTheory.normAt (stdHLat LL ι).b (stdHLat LL ι).X (InfinitePlace.mk σ) x = ‖jE σ x‖ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«norm_jE» := P2M_Formalism_BasicNotions_Examples__NZ_norm_jE_070047b376f7
