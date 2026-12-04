-- Prove2me | Theorems.hex_90.hex_0b.Thm_GlobalTheory_frame_stabiliser_mulEquiv
-- name    : GlobalTheory.frame_stabiliser_mulEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:54.470595+00:00
-- url     : https://prove2.me/theorems/900be384-745b-55bd-b2f6-3411d27daf6b
-- title:
--   Global Theory: frame stabiliser mul Equiv
-- statement:
--   The Global Theory construction uses the frame stabiliser mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L84-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L84-L209

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
  {N ι κ : Type} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {Q : Matrix N (ι ⊕ κ) R} {Qi : Matrix (ι ⊕ κ) N R}

theorem GlobalTheory.frame_stabiliser_mulEquiv (s : R →+* R) (s' : R' →+* R') (e : R ≃+* R')
    (he : ∀ a, e (s a) = s' (e a)) (J : Matrix N N R) (G : Matrix ι ι R) (G' : Matrix κ κ R)
    (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (hD : (Q.map s)ᵀ * J * Q = Matrix.fromBlocks G 0 0 G') (hG' : IsUnit G'.det)
    (U : Subgroup (GL N R)) (hU : ∀ g : GL N R, g ∈ U ↔ (g.1.map s)ᵀ * J * g.1 = J)
    (U' : Subgroup (GL ι R'))
    (hU' : ∀ g : GL ι R', g ∈ U' ↔ (g.1.map s')ᵀ * G.map e * g.1 = G.map e)
    (H : Subgroup U)
    (hH : ∀ x : U, x ∈ H ↔ ∀ b, x.1.1 *ᵥ (fun i => Q i (Sum.inr b)) = fun i => Q i (Sum.inr b)) :
    ∃ Φ : H ≃* U', ∀ (h : H) (y : U'),
      (∀ j, h.1.1.1 *ᵥ (fun l => Q l (Sum.inl j)) =
        ∑ i, e.symm (y.1.1 i j) • (fun l => Q l (Sum.inl i))) ↔ Φ h = y := by sorry
