-- Prove2me | Theorems.hex_af.hex_77.Thm_P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:42:01.72933+00:00
-- url     : https://prove2.me/theorems/af77ccba-f6ea-4a99-9e90-9f5d32747584
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  k Sc le a e2f254362643: P2 M Formalism Basic Notions Parameter Choice  k Sc le a e2f254362643
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  k Sc le a e2f254362643 construction uses the P2 M Formalism Basic Notions Parameter Choice  k Sc le a e2f254362643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L70-L71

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

theorem P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643 (P : ParameterChoice' D L) : (D.R.k : ℝ) * L.Sc ≤ L.sc.a := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«kSc_le_a» := P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643
