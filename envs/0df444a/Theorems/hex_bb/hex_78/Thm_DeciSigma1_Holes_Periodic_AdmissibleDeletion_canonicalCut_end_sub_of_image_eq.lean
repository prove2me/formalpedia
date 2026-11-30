-- Prove2me | Theorems.hex_bb.hex_78.Thm_DeciSigma1_Holes_Periodic_AdmissibleDeletion_canonicalCut_end_sub_of_image_eq
-- name    : DeciSigma1.Holes.Periodic.AdmissibleDeletion.canonicalCut_end_sub_of_image_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:44:54.34084+00:00
-- url     : https://prove2.me/theorems/bb78991d-d2ba-4ae7-858c-6b1fe13ae0b5
-- title:
--   Admissible Deletion: canonical Cut end sub of image eq
-- statement:
--   The Admissible Deletion construction uses the canonical Cut end sub of image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Transport.lean#L380-L386
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Transport.lean#L380-L386

module
public import Mathlib.Tactic.Positivity.Basic
public import Definitions.hex_b9.hex_ee.Def_LeanPool_DeciSigma1_Holes_Periodic_Pieces
public import Definitions.hex_2f.hex_98.Def_LeanPool_DeciSigma1_Holes_Periodic_Transport
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Readers DeciSigma1.Words
open DeciSigma1.Readers.Table
variable {α : Type} {k : ℕ}
open DeciSigma1.Holes.Periodic.AdmissibleDeletion
variable [DecidableEq α] {W : Fin k → List α} {ρ : List α} {N : ℕ} {x : Piece W ρ.length → ℕ}
variable (hx : AdmissibleDeletion W ρ N x)
include hx

theorem DeciSigma1.Holes.Periodic.AdmissibleDeletion.canonicalCut_end_sub_of_image_eq {P : Piece W ρ.length}
    {P' : Piece (editedTuple W ρ N x) ρ.length}
    (hP : hx.imagePiece P = P') {l : Fin k} (hl : P'.coordinate = l) :
    CanonicalCut (W := W) (ρ := ρ) (N := N) (x := x) l (P.stop - ρ.length) (P'.stop - ρ.length)
        := by sorry
