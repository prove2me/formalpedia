-- Prove2me | Theorems.hex_68.hex_a8.Thm_DiscreteGroups_T1_G_absC_unrAt
-- name    : DiscreteGroups.T1.G.absC_unrAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:28:05.611611+00:00
-- url     : https://prove2.me/theorems/68a86c13-e89e-504c-9d0f-77930e5da11e
-- title:
--   G: abs C unr At
-- statement:
--   The G construction uses the abs C unr At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwistSatHolds.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwistSatHolds.lean#L20-L24

import Definitions.hex_29.hex_7b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CTZeroCut
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_83.hex_ed.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwistSatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun Formalism.UG GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem DiscreteGroups.T1.G.absC_unrAt (u : ℂ) (w : HeightOneSpectrum (𝓞 E)) : (Model.absC E u).UnrAt w := by sorry
