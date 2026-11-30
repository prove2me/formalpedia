-- Prove2me | Theorems.hex_bb.hex_1e.Thm_PositivityTheory_RgUd_AB_Pf_pf_lin
-- name    : PositivityTheory.RgUd.AB.Pf.pf_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:34.032517+00:00
-- url     : https://prove2.me/theorems/bb1ed140-717f-5d6a-b0c1-3b38de9b4629
-- title:
--   Pf: pf lin
-- statement:
--   The Pf construction uses the pf lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L117-L127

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
variable [MeasurableSpace k] [BorelSpace k]

theorem PositivityTheory.RgUd.AB.Pf.pf_lin (ν : Measure k) [ν.IsAddHaarMeasure] {T : Type} [TopologicalSpace T] {n : Type} [Fintype n]
    {ψ : AddChar k Circle} {c : kˣ} (hψ : HasConductor ψ c) {F G : T × (n → k) → ℂ} (hF : F ∈ SB (T × (n → k)))
    (hG : G ∈ SB (T × (n → k))) (a b : ℂ) :
    pf ψ (Measure.pi fun _ => ν) (a • F + b • G) = a • pf ψ (Measure.pi fun _ => ν) F + b • pf ψ (Measure.pi fun _ => ν) G := by sorry
