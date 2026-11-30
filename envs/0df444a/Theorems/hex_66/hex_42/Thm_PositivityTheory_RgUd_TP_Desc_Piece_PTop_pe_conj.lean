-- Prove2me | Theorems.hex_66.hex_42.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_pe_conj
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.PTop.pe_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:18:02.637162+00:00
-- url     : https://prove2.me/theorems/6642b510-4389-51a9-bf37-5dda618059eb
-- title:
--   PTop: pe conj
-- statement:
--   The PTop construction uses the pe conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/IsClosedRank.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/IsClosedRank.lean#L55-L63

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Topology
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PTop
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}

theorem PositivityTheory.RgUd.TP.Desc.Piece.PTop.pe_conj {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {d : ℕ} (c : Fin d → Matrix (Fin N) (Fin N) k)
    (hc : ∀ l, c l ∈ Z) {g : GL (Fin N) k} (hg : g ∈ Gz Z) (x : Matrix (Fin N) (Fin N) k) :
    pe c (g.val * x * g⁻¹.val) = g.val * pe c x * g⁻¹.val := by sorry
