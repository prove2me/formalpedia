-- Prove2me | Theorems.hex_7b.hex_f4.Thm_DiscreteGroups_T1_Desc_unitOf
-- name    : DiscreteGroups.T1.Desc.unitOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:32.232059+00:00
-- url     : https://prove2.me/theorems/7bf4247a-366c-5e9d-b375-6177ecbdeb64
-- title:
--   Desc: unit Of
-- statement:
--   The Desc construction uses the unit Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/UnitOf.lean#L164-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/UnitOf.lean#L164-L214

import Mathlib
import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc

theorem DiscreteGroups.T1.Desc.unitOf : PositivityTheory.Rg.BcB.Desc.UnitOf := by sorry
