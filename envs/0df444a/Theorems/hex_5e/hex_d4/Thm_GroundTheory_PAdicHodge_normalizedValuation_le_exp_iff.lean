-- Prove2me | Theorems.hex_5e.hex_d4.Thm_GroundTheory_PAdicHodge_normalizedValuation_le_exp_iff
-- name    : GroundTheory.PAdicHodge.normalizedValuation_le_exp_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:28.667997+00:00
-- url     : https://prove2.me/theorems/5ed482c0-77cf-58ce-8310-bc81bcc649e2
-- title:
--   PAdic Hodge: normalized Valuation le exp iff
-- statement:
--   The PAdic Hodge construction uses the normalized Valuation le exp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean#L79-L87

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

theorem GroundTheory.PAdicHodge.normalizedValuation_le_exp_iff (y : F) (m : ℤ) :
    normalizedValuation F y ≤ WithZero.exp (-m) ↔ nrm K (y : Ω) ≤ unifNrm F ^ m := by sorry
