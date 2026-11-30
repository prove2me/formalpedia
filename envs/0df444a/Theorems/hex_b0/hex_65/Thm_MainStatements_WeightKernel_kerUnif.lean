-- Prove2me | Theorems.hex_b0.hex_65.Thm_MainStatements_WeightKernel_kerUnif
-- name    : MainStatements.WeightKernel.kerUnif
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:48.718017+00:00
-- url     : https://prove2.me/theorems/b065ce71-0c22-55a0-83e7-13e4cc4cce7c
-- title:
--   Weight Kernel: ker Unif
-- statement:
--   The Weight Kernel construction uses the ker Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PKerUnif.lean#L25-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PKerUnif.lean#L25-L87

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_2d.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PKerUnif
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
open MainStatements.WeightKernel.PKerUnif

theorem MainStatements.WeightKernel.kerUnif : SmoothSum → ClosedGraph → KerUnif := by sorry
