-- Prove2me | Theorems.hex_9c.hex_09.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_isOpen_ker
-- name    : PositivityTheory.RgUd.Form.U.Lift2.AvA.isOpen_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:46.869311+00:00
-- url     : https://prove2.me/theorems/9c0922c6-699a-5b65-a20c-f1e8023daa04
-- title:
--   Av A: is Open ker
-- statement:
--   The Av A construction uses the is Open ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SumCharEqZero.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SumCharEqZero.lean#L148-L150

import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
import Definitions.hex_ce.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_KerOpen
import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Theorems.hex_70.hex_8b.Thm_PositivityTheory_RgUd_Form_U_Lift2_KerOpen_isOpen_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA

theorem PositivityTheory.RgUd.Form.U.Lift2.AvA.isOpen_ker {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (φ : AddChar k Circle) (hφ : Continuous φ) : IsOpen {x : k | φ x = 1} := by sorry
