-- Prove2me | Theorems.hex_ab.hex_05.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Piece_PAsm2_conj_pow__231349e7cc0b
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Piece_PAsm2_conj_pow__231349e7cc0b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:58:01.643183+00:00
-- url     : https://prove2.me/theorems/ab054510-8b18-49ca-ad6c-0ae3ff2ce41a
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Piece PAsm2 conj pow  231349e7cc0b: P2 M Positivity Theory Rg Ud TP Desc Piece PAsm2 conj pow  231349e7cc0b
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Piece PAsm2 conj pow  231349e7cc0b construction uses the P2 M Positivity Theory Rg Ud TP Desc Piece PAsm2 conj pow  231349e7cc0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/RootsFinite.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/RootsFinite.lean#L11-L17

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Definitions.hex_f8.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_RootsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PAsm2
open Polynomial PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Piece_PAsm2_conj_pow__231349e7cc0b {N : ℕ} (g : GL (Fin N) k) (y : Matrix (Fin N) (Fin N) k) (n : ℕ) :
    (g.val * y * g⁻¹.val) ^ n = g.val * y ^ n * g⁻¹.val := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Piece».«PAsm2».«conj_pow'» := P2M_PositivityTheory_RgUd_TP_Desc_Piece_PAsm2_conj_pow__231349e7cc0b
