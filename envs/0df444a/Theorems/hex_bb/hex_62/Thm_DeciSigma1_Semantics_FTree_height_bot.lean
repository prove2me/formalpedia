-- Prove2me | Theorems.hex_bb.hex_62.Thm_DeciSigma1_Semantics_FTree_height_bot
-- name    : DeciSigma1.Semantics.FTree.height_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:51:55.344309+00:00
-- url     : https://prove2.me/theorems/bb622f46-e5d1-41cc-9346-bb68b8ca81ba
-- title:
--   FTree: height bot
-- statement:
--   The FTree construction uses the height bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Satisfiability/Decide.lean#L163-L163
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Satisfiability/Decide.lean#L163-L163

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_29.hex_06.Def_LeanPool_DeciSigma1_Semantics_Selector
public import Definitions.hex_b5.hex_27.Def_LeanPool_DeciSigma1_Automata_Constraints
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_36.hex_37.Def_LeanPool_DeciSigma1_Satisfiability_Decide
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics DeciSigma1.Semantics.FTree
open DeciSigma1.Constraints DeciSigma1.Constraints.PathBounds DeciSigma1.Semantics
variable {n : ℕ} {V : Type*} [Fintype V] {Γ : List (LitT n V)}

theorem DeciSigma1.Semantics.FTree.height_bot : (bot : FTree n).height = 0 := by sorry

attribute [defeq] DeciSigma1.Semantics.FTree.height_bot
