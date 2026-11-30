-- Prove2me | Theorems.hex_4d.hex_a4.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PDich_pi_below
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.PDich.pi_below
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:49:31.472133+00:00
-- url     : https://prove2.me/theorems/4da40b98-6ec8-5238-b823-9123d54c026f
-- title:
--   PDich: pi below
-- statement:
--   The PDich construction uses the pi below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/PiBelow.lean#L106-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/PiBelow.lean#L106-L139

import Definitions.hex_91.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
import Definitions.hex_f1.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PiBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PDich
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {A : Subalgebra k (Matrix (Fin N) (Fin N) k)}

theorem PositivityTheory.RgUd.TP.Desc.Piece.PDich.pi_below (hA : CR A) : ∀ (n : ℕ) (g : Matrix (Fin N) (Fin N) k), g.rank = n → g ∈ A → IsIdempotentElem g → g ≠ 0 →
    ∃ p ∈ primIdem A, p * g = p := by sorry
