-- Prove2me | Theorems.hex_63.hex_90.Thm_P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a
-- name    : P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:24.357293+00:00
-- url     : https://prove2.me/theorems/6390f1b8-dd87-578b-b61c-57aa1437dade
-- title:
--   P2 M Ground Theory PAdic Hodge coe zpow  6f7f973fea2a: P2 M Ground Theory PAdic Hodge coe zpow  6f7f973fea2a
-- statement:
--   The P2 M Ground Theory PAdic Hodge coe zpow  6f7f973fea2a construction uses the P2 M Ground Theory PAdic Hodge coe zpow  6f7f973fea2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L30-L31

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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]

theorem P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a (a : F) (k : ℤ) : ((a ^ k : F) : Ω) = (a : Ω) ^ k := by sorry

alias «GroundTheory».«PAdicHodge».«coe_zpow'» := P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a
