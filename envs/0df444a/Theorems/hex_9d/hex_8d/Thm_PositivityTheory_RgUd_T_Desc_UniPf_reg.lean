-- Prove2me | Theorems.hex_9d.hex_8d.Thm_PositivityTheory_RgUd_T_Desc_UniPf_reg
-- name    : PositivityTheory.RgUd.T.Desc.UniPf.reg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:03.089342+00:00
-- url     : https://prove2.me/theorems/9d8d4715-7314-548a-bd63-933073cb5dc1
-- title:
--   Uni Pf: reg
-- statement:
--   The Uni Pf construction uses the reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L18-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L18-L73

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

theorem PositivityTheory.RgUd.T.Desc.UniPf.reg {n : ℕ} {k : Type} [Field k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    (x : Matrix (Fin n) (Fin n) k)
    (hx : x ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) :
    ∃ g ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)), x * g * x = x := by sorry
