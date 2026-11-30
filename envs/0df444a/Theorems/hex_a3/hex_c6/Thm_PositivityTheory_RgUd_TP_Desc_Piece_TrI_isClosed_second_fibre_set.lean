-- Prove2me | Theorems.hex_a3.hex_c6.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_isClosed_second_fibre_set
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrI.isClosed_second_fibre_set
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:36.359269+00:00
-- url     : https://prove2.me/theorems/a3c665ba-b380-581b-9fa1-c734eee6fb79
-- title:
--   Tr I: is Closed second fibre set
-- statement:
--   The Tr I construction uses the is Closed second fibre set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L248-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L248-L254

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q) (τ : Fin D.m → ℕ)
variable {D τ}
variable (D τ)
variable {D τ}

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrI.isClosed_second_fibre_set (hOC : OrbClosed k) (hZ : CR Z) (x₀ : Matrix (Fin N) (Fin N) k) : IsClosed (Ys2 D τ x₀) := by sorry
