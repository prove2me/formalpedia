-- Prove2me | Theorems.hex_af.hex_e6.Thm_PositivityTheory_RgUd_AB_Pf_det_pfTrGL
-- name    : PositivityTheory.RgUd.AB.Pf.det_pfTrGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:19.297551+00:00
-- url     : https://prove2.me/theorems/afe6b7b7-e8ce-56d3-a711-a2cbed507107
-- title:
--   Pf: det pf Tr GL
-- statement:
--   The Pf construction uses the det pf Tr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/DetPfTrGL.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/DetPfTrGL.lean#L17-L20

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_5e.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetPfTrGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.AB.Pf.det_pfTrGL {n : ℕ} (h : GL (Fin (n + 1)) k) :
    GeneralLinearGroup.det (pfTrGL h) = GeneralLinearGroup.det h := by sorry
