-- Prove2me | Theorems.hex_7a.hex_75.Thm_Formalism_FourierDecayAlt_P_CutBP_CompactFormNormalFormDomination_nfTopIdAll_of_dom
-- name    : Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopIdAll_of_dom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T23:49:15.791849+00:00
-- url     : https://prove2.me/theorems/7a75e3f2-aeee-5ffc-816d-54f373f46b06
-- title:
--   Compact Form Normal Form Domination: nf Top Id All of dom
-- statement:
--   The Compact Form Normal Form Domination construction uses the nf Top Id All of dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalC.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalC.lean#L12-L14

import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
import Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
import Definitions.hex_72.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFJCutFF
import Definitions.hex_10.hex_6b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFHatProdKBS
import Definitions.hex_a5.hex_06.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalC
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

theorem Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopIdAll_of_dom (h3 : NFTopDomAll) : NFTopIdAll := by sorry
