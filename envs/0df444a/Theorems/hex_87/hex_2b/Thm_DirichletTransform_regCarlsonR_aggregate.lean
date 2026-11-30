-- Prove2me | Theorems.hex_87.hex_2b.Thm_DirichletTransform_regCarlsonR_aggregate
-- name    : DirichletTransform.regCarlsonR_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:54.086131+00:00
-- url     : https://prove2.me/theorems/872b027b-45d8-5c6c-bebe-9ba9b199cefa
-- title:
--   Dirichlet Transform: reg Carlson R aggregate
-- statement:
--   Equal-node aggregation for regularized `R` polynomials at every complex parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L39-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L39-L47

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.regCarlsonR_aggregate {q : ι → κ} (hq : Function.Surjective q)
    (n : ℕ) (z : κ → ℂ) (b : ι → ℂ) :
    regCarlsonR n (z ∘ q) b = regCarlsonR n z (stdSimplexAggregate q b) := by sorry
