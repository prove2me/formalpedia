-- Prove2me | Theorems.hex_a8.hex_6b.Thm_P2M_GroundTheory_PAdicHodge_finiteDimensional_upperField__e0bbc1205a3f
-- name    : P2M_GroundTheory_PAdicHodge_finiteDimensional_upperField__e0bbc1205a3f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:02.636618+00:00
-- url     : https://prove2.me/theorems/a86b9b80-ca8c-5ce0-89e3-e4d6916d97c9
-- title:
--   P2 M Ground Theory PAdic Hodge finite Dimensional upper Field  e0bbc1205a3f: P2 M Ground Theory PAdic Hodge finite Dimensional upper Field  e0bbc1205a3f
-- statement:
--   The P2 M Ground Theory PAdic Hodge finite Dimensional upper Field  e0bbc1205a3f construction uses the P2 M Ground Theory PAdic Hodge finite Dimensional upper Field  e0bbc1205a3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L34-L35

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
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
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
variable {L : IntermediateField K Ω} [IsGalois K L]
variable (hL : IsAPF K Ω L)
include hL

theorem P2M_GroundTheory_PAdicHodge_finiteDimensional_upperField__e0bbc1205a3f (u : ℝ) : FiniteDimensional K (upperField K Ω L u) := by sorry

alias «GroundTheory».«PAdicHodge».«finiteDimensional_upperField'» := P2M_GroundTheory_PAdicHodge_finiteDimensional_upperField__e0bbc1205a3f
