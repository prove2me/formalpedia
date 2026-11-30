-- Prove2me | Theorems.hex_7b.hex_5a.Thm_DeciSigma1_Holes_Fresh_mem_relativeCuts
-- name    : DeciSigma1.Holes.Fresh.mem_relativeCuts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:55:39.422179+00:00
-- url     : https://prove2.me/theorems/7b5a49ad-bae1-45b9-b667-d06c6d2f5644
-- title:
--   Fresh: mem relative Cuts
-- statement:
--   The Fresh construction uses the mem relative Cuts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Bound.lean#L424-L431
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Bound.lean#L424-L431

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}

theorem DeciSigma1.Holes.Fresh.mem_relativeCuts {A : Finset ℕ} {s e p : ℕ} :
    p ∈ relativeCuts A s e ↔ 0 < p ∧ s + p ≤ e ∧ s + p ∈ A := by sorry
