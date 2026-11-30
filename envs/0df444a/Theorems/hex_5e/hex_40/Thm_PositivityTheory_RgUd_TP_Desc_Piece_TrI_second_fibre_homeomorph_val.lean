-- Prove2me | Theorems.hex_5e.hex_40.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_second_fibre_homeomorph_val
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrI.second_fibre_homeomorph_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:45.533667+00:00
-- url     : https://prove2.me/theorems/5e40710f-0687-5c18-b5ee-de682d70a108
-- title:
--   Tr I: second fibre homeomorph val
-- statement:
--   The Tr I construction uses the second fibre homeomorph val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L322-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L322-L322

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
variable {hOH : OrbHom k} {hZ : CR Z} {x₀ : Matrix (Fin N) (Fin N) k} {hx₀ : x₀ ∈ piece D τ}
  {e₂ : GL (Fin N) k ⧸ GzS (Sx D x₀) ≃ₜ Orb (fun j => pe (D.a j) x₀)}
  (he₂ : ∀ g : GL (Fin N) k, ((e₂ g : Orb (fun j => pe (D.a j) x₀)) : Fin D.r → _) = fun j => cj g (pe (D.a j) x₀))
include he₂

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrI.second_fibre_homeomorph_val (y : Fib (p2 D τ hOH hZ hx₀ e₂)) : (hY2 he₂ y).1 = (ew D y.1.1.1 y.1.1.2.1, y.1.1.2.2) := by sorry
