-- Prove2me | Theorems.hex_5c.hex_c7.Thm_GlobalTheory_LevNorm_loc_split
-- name    : GlobalTheory.LevNorm.loc_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:38:44.348868+00:00
-- url     : https://prove2.me/theorems/5cc7e2ac-ea8b-4b15-b4eb-040b7b0c57f6
-- title:
--   Lev Norm: loc split
-- statement:
--   The Lev Norm construction uses the loc split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L64-L84

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPatternStatement
import Definitions.hex_a4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevelStatement
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGeneratorsStatement
import Definitions.hex_9f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrixStatement
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTopStatement
import Definitions.hex_9e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobalStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponentStatement
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOneWithResiduesAtSplitPlacesStatement
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] (r : ∀ Q, S →+* k Q)
  (σ : A →+* A) {n : ℕ} (ρ κ : ℕ) (G : GL (Fin n) S) (T : Finset P) (ψ : ∀ Q, AddChar (k Q) ℂ) (a : ∀ Q, Fin n → Fin n → k Q)
variable {r σ ρ κ G T ψ a} (Z : PlaceSys A S P k r)

theorem GlobalTheory.LevNorm.loc_split (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S)
    (hG : cT σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    {Q Q' : P} (h : σ (Z.e Q) = Z.e Q') (hne : Q ≠ Q') (hQ' : Q' ∉ T) {f : Z.O Q →+* k Q} (hf : ∀ s, f (Z.pO Q s) = r Q s)
    {m : GL (Fin n) A} (hm : Keeps r σ ρ κ G T ψ a m) (y : GL (Fin n) (Z.O Q)) (hy : Q ∈ T → bc f y ∈ unipSym (k Q) n ρ κ) :
    ∃ y' : GL (Fin n) (Z.O Q), bc (Z.O Q).subtype y' = bc (Z.p Q) m * bc (Z.O Q).subtype y * (bc (Z.p Q) m)⁻¹ ∧
      (Q ∈ T → bc f y' ∈ unipSym (k Q) n ρ κ ∧ ψ Q (edgeVal ρ κ (a Q) (bc f y')) = ψ Q (edgeVal ρ κ (a Q) (bc f y))) := by sorry
