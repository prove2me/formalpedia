-- Prove2me | Theorems.hex_9f.hex_90.Thm_GroundTheory_PAdicHodge_APFData_mem_H_iff
-- name    : GroundTheory.PAdicHodge.APFData.mem_H_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:28.04609+00:00
-- url     : https://prove2.me/theorems/9f90b307-4769-5eee-a1cb-456de7d685aa
-- title:
--   APFData: mem H iff
-- statement:
--   The APFData construction uses the mem H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L233-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L233-L254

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

theorem GroundTheory.PAdicHodge.APFData.mem_H_iff (n : ℕ) (g : Gal((d.F (n + 1) : IntermediateField K Ω)/K)) :
    g ∈ d.H n ↔ ∀ z : (d.F (n + 1) : IntermediateField K Ω),
      (z : Ω) ∈ (d.F n : IntermediateField K Ω) → (g z : Ω) = z := by sorry
