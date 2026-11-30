-- Prove2me | Theorems.hex_7c.hex_6f.Thm_GroundTheory_Automorphic_UnitaryRep_ccToL1_add
-- name    : GroundTheory.Automorphic.UnitaryRep.ccToL1_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:38.838532+00:00
-- url     : https://prove2.me/theorems/7c6fb977-65fe-5ce3-9db2-7babfd2b38d0
-- title:
--   Unitary Rep: cc To L1 add
-- statement:
--   The Unitary Rep construction uses the cc To L1 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L16-L20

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

theorem GroundTheory.Automorphic.UnitaryRep.ccToL1_add (f g : CompactlySupportedContinuousMap G ℂ) :
    ccToL1 μ (f + g) = ccToL1 μ f + ccToL1 μ g := by sorry
