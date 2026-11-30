-- Prove2me | Theorems.hex_c0.hex_12.Thm_GroundTheory_Automorphic_UnitaryRep_ccToL1_sum
-- name    : GroundTheory.Automorphic.UnitaryRep.ccToL1_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:32.144312+00:00
-- url     : https://prove2.me/theorems/c012b10b-dcab-5310-a20d-c4937e77750e
-- title:
--   Unitary Rep: cc To L1 sum
-- statement:
--   The Unitary Rep construction uses the cc To L1 sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L26-L31

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.UnitaryRep.ccToL1_sum {ι : Type*} (s : Finset ι) (f : ι → CompactlySupportedContinuousMap G ℂ) :
    ccToL1 μ (∑ i ∈ s, f i) = ∑ i ∈ s, ccToL1 μ (f i) := by sorry
