-- Prove2me | Theorems.hex_6d.hex_d3.Thm_MainStatements_WeightKernel_bumpOn
-- name    : MainStatements.WeightKernel.bumpOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:50.47293+00:00
-- url     : https://prove2.me/theorems/6dd3d19a-e6e3-5ba6-8e71-9fb6b792c7e7
-- title:
--   Weight Kernel: bump On
-- statement:
--   The Weight Kernel construction uses the bump On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PBumpOn.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PBumpOn.lean#L10-L28

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_c5.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PBumpOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel

theorem MainStatements.WeightKernel.bumpOn : BumpOn := by sorry
