-- Prove2me | Theorems.hex_a5.hex_e2.Thm_PositivityTheory_RgUd_AB_Pf_mem_supportedIn_iff
-- name    : PositivityTheory.RgUd.AB.Pf.mem_supportedIn_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:08.839526+00:00
-- url     : https://prove2.me/theorems/a5e2116f-03f6-55b6-bd7b-f53060fd3ef6
-- title:
--   Pf: mem supported In iff
-- statement:
--   The Pf construction uses the mem supported In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L12-L18

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
  GlobalTheory.SplitDict
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.AB.Pf.mem_supportedIn_iff {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℂ} :
    f ∈ supportedIn U ↔ f ∈ SB X ∧ Function.support f ⊆ U := by sorry
