-- Prove2me | Theorems.hex_ce.hex_ce.Thm_GroundTheory_PAdicHodge_upperRamificationGroup_eq_of_mem_Ioc
-- name    : GroundTheory.PAdicHodge.upperRamificationGroup_eq_of_mem_Ioc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:24.449669+00:00
-- url     : https://prove2.me/theorems/cece84ab-6585-50e5-a2d7-5f548756316c
-- title:
--   PAdic Hodge: upper Ramification Group eq of mem Ioc
-- statement:
--   The PAdic Hodge construction uses the upper Ramification Group eq of mem Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L236-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L236-L249

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.PAdicHodge.upperRamificationGroup_eq_of_mem_Ioc (n : ℕ) {w : ℝ}
    (hw : w ∈ Set.Ioc (herbrandPhi K L n) (herbrandPhi K L (n + 1))) :
    upperRamificationGroup K L w = lowerRamificationGroup K L ((n : ℤ) + 1) := by sorry
