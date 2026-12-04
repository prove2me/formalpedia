-- Prove2me | Theorems.hex_75.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_slK_apply_888707e0f41c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_slK_apply_888707e0f41c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:59.427778+00:00
-- url     : https://prove2.me/theorems/75c3eb71-27af-5e2a-90fe-782b076d0144
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sl K apply 888707e0f41c: P2 M Formalism Basic Notions Examples  NZ sl K apply 888707e0f41c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sl K apply 888707e0f41c construction uses the P2 M Formalism Basic Notions Examples  NZ sl K apply 888707e0f41c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L50-L50

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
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
variable (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] [DecidableEq ι]
variable {K ι} (σ : K →+* ℂ)

theorem P2M_Formalism_BasicNotions_Examples__NZ_slK_apply_888707e0f41c (x : ι → K) (c : ι) (y : Unit) : slK σ x c y = σ (x c) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«slK_apply» := P2M_Formalism_BasicNotions_Examples__NZ_slK_apply_888707e0f41c
