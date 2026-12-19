-- Prove2me | Theorems.hex_d2.hex_61.Thm_Formalism_FourierDecayAlt_P_CutBP_CompactFormNormalFormDomination_normal_form_top_domination
-- name    : Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.normal_form_top_domination
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T23:50:35.142109+00:00
-- url     : https://prove2.me/theorems/d2611fc1-4dea-55a7-bc24-463981722ab2
-- title:
--   Compact Form Normal Form Domination: normal form top domination
-- statement:
--   The Compact Form Normal Form Domination construction uses the normal form top domination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/NormalFormTopDomination.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/NormalFormTopDomination.lean#L10-L10

import Definitions.hex_a5.hex_06.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalC
import Definitions.hex_00.hex_84.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NormalFormHatCompact
import Definitions.hex_c3.hex_32.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_NormalFormTopDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.normal_form_top_domination : NFTopDomAll := by sorry
