-- Prove2me | Theorems.hex_70.hex_d9.Thm_GroundTheory_Automorphic_Measures_isPiSystem_smallCosets
-- name    : GroundTheory.Automorphic.Measures.isPiSystem_smallCosets
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:17:39.124568+00:00
-- url     : https://prove2.me/theorems/70d90425-bb60-4999-8a2d-f33440ec2b05
-- title:
--   Measures: is Pi System small Cosets
-- statement:
--   The Measures construction uses the is Pi System small Cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Measures.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Measures.lean#L53-L57

import Mathlib
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_1f.hex_3c.Def_GroundTheory_AutomorphicForms_MeasuresChart
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (K : Subgroup G)

theorem GroundTheory.Automorphic.Measures.isPiSystem_smallCosets : IsPiSystem (smallCosets K) := by sorry
