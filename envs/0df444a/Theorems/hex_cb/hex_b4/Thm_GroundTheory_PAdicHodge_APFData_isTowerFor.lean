-- Prove2me | Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor
-- name    : GroundTheory.PAdicHodge.APFData.isTowerFor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:54.206243+00:00
-- url     : https://prove2.me/theorems/cbb415f9-d002-52ba-86c2-fb1518971ec7
-- title:
--   APFData: is Tower For
-- statement:
--   The APFData construction uses the is Tower For property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L271-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L271-L277

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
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
  {L : IntermediateField K Ω} [IsGalois K L]
open GroundTheory.PAdicHodge.APFData
variable (d : APFData L)

theorem GroundTheory.PAdicHodge.APFData.isTowerFor (hinf : ¬ FiniteDimensional K L) : (d.tower hinf).IsTowerFor L := by sorry
