-- Prove2me | Theorems.hex_b4.hex_09.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_ge_a79d0a11d79d
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__Sc_ge_a79d0a11d79d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:49:54.487807+00:00
-- url     : https://prove2.me/theorems/b409411a-1fe7-5285-a905-f3f35432a1d4
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  Sc ge a79d0a11d79d: P2 M Formalism Basic Notions Parameter Choice  Sc ge a79d0a11d79d
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  Sc ge a79d0a11d79d construction uses the P2 M Formalism Basic Notions Parameter Choice  Sc ge a79d0a11d79d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L55-L68

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_BasicNotions_ParameterChoice__Sc_ge_a79d0a11d79d (P : ParameterChoice' D L) : 4096 * (D.R.k : ℝ) ^ 2 ≤ L.Sc := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«Sc_ge» := P2M_Formalism_BasicNotions_ParameterChoice__Sc_ge_a79d0a11d79d
