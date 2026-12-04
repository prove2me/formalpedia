-- Prove2me | Theorems.hex_d6.hex_44.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eE_apply_94ab6a660f1d
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eE_apply_94ab6a660f1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:26:30.86663+00:00
-- url     : https://prove2.me/theorems/d6443c5c-8909-5c68-b9dc-46d1b391707d
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e E apply 94ab6a660f1d: P2 M Formalism Basic Notions Examples  NZ e E apply 94ab6a660f1d
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e E apply 94ab6a660f1d construction uses the P2 M Formalism Basic Notions Examples  NZ e E apply 94ab6a660f1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L17-L17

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_eE_apply_94ab6a660f1d (φ : MuN ι) (c : ι) (y : Unit) : eE ι φ c y = φ c := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eE_apply» := P2M_Formalism_BasicNotions_Examples__NZ_eE_apply_94ab6a660f1d
