-- Prove2me | Theorems.hex_93.hex_b9.Thm_GlobalTheory_AdjDatumMove_red_mul
-- name    : GlobalTheory.AdjDatumMove.red_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:09:32.568369+00:00
-- url     : https://prove2.me/theorems/93b9bbee-6a0f-5566-9804-c0aee1bd64a4
-- title:
--   Adj Datum Move: red mul
-- statement:
--   The Adj Datum Move construction uses the red mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L105-L125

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
open Classical

theorem GlobalTheory.AdjDatumMove.red_mul {A : Type} [CommRing A] (R : Subring A) {a b : ℕ} (y : Matrix (Fin a) (Fin a) R)
    (z : Matrix (Fin b) (Fin b) R) {N N' : Matrix (Fin a) (Fin b) A} (hN : ∀ i j, N i j ∈ R)
    (e : N' = y.map R.subtype * N * z.map R.subtype) :
    (∀ i j, N' i j ∈ R) ∧ ∀ {κ : Type} [CommRing κ] (φ : R →+* κ),
      (Matrix.of fun i j => if h : N' i j ∈ R then φ ⟨N' i j, h⟩ else 0) =
        y.map φ * (Matrix.of fun i j => if h : N i j ∈ R then φ ⟨N i j, h⟩ else 0) * z.map φ := by sorry
