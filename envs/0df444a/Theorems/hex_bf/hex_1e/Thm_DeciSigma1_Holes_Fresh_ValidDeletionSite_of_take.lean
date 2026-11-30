-- Prove2me | Theorems.hex_bf.hex_1e.Thm_DeciSigma1_Holes_Fresh_ValidDeletionSite_of_take
-- name    : DeciSigma1.Holes.Fresh.ValidDeletionSite.of_take
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:03:45.534781+00:00
-- url     : https://prove2.me/theorems/bf1e1f07-136a-4a90-9910-fedf956449f5
-- title:
--   Valid Deletion Site: of take
-- statement:
--   The Valid Deletion Site construction uses the of take property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Deletion.lean#L131-L140
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Deletion.lean#L131-L140

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_13.hex_d9.Def_LeanPool_DeciSigma1_Holes_Fresh_Parsing
public import Definitions.hex_02.hex_05.Def_LeanPool_DeciSigma1_Words_Deletion
public import Mathlib.Data.Finset.Max
public import Definitions.hex_01.hex_65.Def_LeanPool_DeciSigma1_Holes_Fresh_Deletion
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers DeciSigma1.Words
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ}
variable {W : Fin k → List α}

theorem DeciSigma1.Holes.Fresh.ValidDeletionSite.of_take {t : ℕ} {x x' : List α} {c δ p : ℕ}
    (h : ValidDeletionSite W t x c δ)
    (hx : x'.take p = x.take p) (hp : c + δ ≤ p) (hlen : c + δ ≤ x'.length) :
    ValidDeletionSite W t x' c δ := by sorry
