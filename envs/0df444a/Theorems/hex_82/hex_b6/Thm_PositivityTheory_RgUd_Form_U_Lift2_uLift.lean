-- Prove2me | Theorems.hex_82.hex_b6.Thm_PositivityTheory_RgUd_Form_U_Lift2_uLift
-- name    : PositivityTheory.RgUd.Form.U.Lift2.uLift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:37:59.638938+00:00
-- url     : https://prove2.me/theorems/82b61a25-ec34-55f0-951c-839804bbec81
-- title:
--   Lift2: u Lift
-- statement:
--   The Lift2 construction uses the u Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/ULift.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/ULift.lean#L8-L8

import Definitions.hex_dc.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_MeasurableSpaceFourthLift
import Definitions.hex_72.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_ULiftOfAbs
import Definitions.hex_cb.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_ULift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Lift2.uLift : PositivityTheory.RgUd.Form.U.ULift k := by sorry
