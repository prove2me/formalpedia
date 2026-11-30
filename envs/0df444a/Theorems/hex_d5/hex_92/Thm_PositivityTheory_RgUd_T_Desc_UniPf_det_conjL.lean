-- Prove2me | Theorems.hex_d5.hex_92.Thm_PositivityTheory_RgUd_T_Desc_UniPf_det_conjL
-- name    : PositivityTheory.RgUd.T.Desc.UniPf.det_conjL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:52.450017+00:00
-- url     : https://prove2.me/theorems/d592c033-4399-5714-b7bd-0bbd0710f618
-- title:
--   Uni Pf: det conj L
-- statement:
--   The Uni Pf construction uses the det conj L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L148-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L148-L164

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_e4.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CommutingInverses_InvCommOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.UniPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.UniPf.det_conjL [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (h : GL (Fin n) k)
    (hh : h ∈ Gz Z) : LinearMap.det (conjL Z h hh) = 1 := by sorry
