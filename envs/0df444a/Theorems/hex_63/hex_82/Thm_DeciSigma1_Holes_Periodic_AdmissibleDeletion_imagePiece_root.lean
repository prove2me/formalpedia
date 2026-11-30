-- Prove2me | Theorems.hex_63.hex_82.Thm_DeciSigma1_Holes_Periodic_AdmissibleDeletion_imagePiece_root
-- name    : DeciSigma1.Holes.Periodic.AdmissibleDeletion.imagePiece_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:42:10.358826+00:00
-- url     : https://prove2.me/theorems/6382a2fd-1d48-408b-8aed-2f04fe73d51f
-- title:
--   Admissible Deletion: image Piece root
-- statement:
--   The Admissible Deletion construction uses the image Piece root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L388-L395
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L388-L395

module
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_b9.hex_ee.Def_LeanPool_DeciSigma1_Holes_Periodic_Pieces
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Readers DeciSigma1.Words
open DeciSigma1.Readers.Table
variable {α S : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α} {ρ : List α}
open DeciSigma1.Holes.Periodic.AdmissibleDeletion
variable {N : ℕ} {x : Piece W ρ.length → ℕ} (hx : AdmissibleDeletion W ρ N x)
include hx

theorem DeciSigma1.Holes.Periodic.AdmissibleDeletion.imagePiece_root (P : Piece W ρ.length) : (hx.imagePiece P).root = P.root := by sorry
