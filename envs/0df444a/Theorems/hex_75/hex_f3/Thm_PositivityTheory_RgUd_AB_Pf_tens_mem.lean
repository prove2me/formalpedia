-- Prove2me | Theorems.hex_75.hex_f3.Thm_PositivityTheory_RgUd_AB_Pf_tens_mem
-- name    : PositivityTheory.RgUd.AB.Pf.tens_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:32.130819+00:00
-- url     : https://prove2.me/theorems/75f335d3-98f5-5e41-9bc5-318bcfc192f6
-- title:
--   Pf: tens mem
-- statement:
--   The Pf construction uses the tens mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/IsLocallyConstantIndicatorOne.lean#L83-L92

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.RgUd.AB.Pf.tens_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {f : X → ℂ}
    (hf : f ∈ SB X) {E : Set Y} (hEo : IsOpen E) (hEc : IsCompact E) :
    (fun q : X × Y => f q.1 * E.indicator 1 q.2) ∈ SB (X × Y) := by sorry
