-- Prove2me | Theorems.hex_83.hex_7a.Thm_P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a
-- name    : P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:40:01.998755+00:00
-- url     : https://prove2.me/theorems/837a8db5-82fc-5609-9951-fe4365d48ee9
-- title:
--   P2 M Positivity Theory Rg Ud TP Loc Uni index Sym  90407f13551a: P2 M Positivity Theory Rg Ud TP Loc Uni index Sym  90407f13551a
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Loc Uni index Sym  90407f13551a construction uses the P2 M Positivity Theory Rg Ud TP Loc Uni index Sym  90407f13551a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/IndexSym.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/IndexSym.lean#L87-L101

import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Definitions.hex_bf.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_UnimodOfIndexSym
import Definitions.hex_fe.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_DetMulLeftEq
import Definitions.hex_91.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_IndexSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Uni
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a (hT : TraceForm k) : IndexSym (k := k) := by sorry

alias «PositivityTheory».«RgUd».«TP».«Loc».«Uni».«indexSym'» := P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a
