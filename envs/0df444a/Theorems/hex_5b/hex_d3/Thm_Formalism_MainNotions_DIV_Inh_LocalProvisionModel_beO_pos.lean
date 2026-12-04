-- Prove2me | Theorems.hex_5b.hex_d3.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_pos
-- name    : Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:03:57.972288+00:00
-- url     : https://prove2.me/theorems/5bd32cbb-cc11-5139-9123-c1c6cdc91cf6
-- title:
--   Local Provision Model: be O pos
-- statement:
--   The Local Provision Model construction uses the be O pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L110-L117

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)

theorem Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_pos (a : 𝓞 D.host.E) (h : a ≠ 0) : 0 < beO D a a := by sorry
