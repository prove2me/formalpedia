-- Prove2me | Theorems.hex_4e.hex_f9.Thm_GroundTheory_Automorphic_indicatorOne_apply
-- name    : GroundTheory.Automorphic.indicatorOne_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:57.047352+00:00
-- url     : https://prove2.me/theorems/4ef9607f-559a-549d-b397-e7f277474c14
-- title:
--   Automorphic: indicator One apply
-- statement:
--   The Automorphic construction uses the indicator One apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L197-L199

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GroundTheory.Automorphic.indicatorOne_apply (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (x : G) :
    indicatorOne K hK x = (K : Set G).indicator 1 x := by sorry
