-- Prove2me | Theorems.hex_5b.hex_8d.Thm_GlobalTheory_AdjDatumMove_adj_frame_move
-- name    : GlobalTheory.AdjDatumMove.adj_frame_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:09:39.461146+00:00
-- url     : https://prove2.me/theorems/5b8d0467-3cbf-5762-8be7-d8c415d3f1ad
-- title:
--   Adj Datum Move: adj frame move
-- statement:
--   The Adj Datum Move construction uses the adj frame move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L94-L102

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.AdjDatumMove.adj_frame_move {A B : Type} [CommRing A] [CommRing B] (c : A →+* A) (f : A →+* B) {a b : ℕ}
    (G' g gi : Matrix (Fin a) (Fin a) A) (H h hi : Matrix (Fin b) (Fin b) A) (x : Matrix (Fin b) (Fin a) A)
    (β y : Matrix (Fin a) (Fin a) B) (γ z : Matrix (Fin b) (Fin b) B)
    (h1 : G' * (gi.map c).transpose = g * G') (h2 : H * hi = (h.map c).transpose * H)
    (h3 : β * g.map f = y * β) (h4 : hi.map f * γ = γ * z) :
    β * (G' * ((h * x * gi).map c).transpose * H).map f * γ =
      y * (β * (G' * (x.map c).transpose * H).map f * γ) * z := by sorry
