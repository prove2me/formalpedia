-- Prove2me | Theorems.hex_5e.hex_62.Thm_SumsDifferences_CoupledForms_Det_mem
-- name    : SumsDifferences.CoupledForms.Det.mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:37:39.413361+00:00
-- url     : https://prove2.me/theorems/5e62dd34-5952-43a5-a65b-bced1e63d2c4
-- title:
--   Det: mem
-- statement:
--   A member of `l` is determined by `l`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L405-L407
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L405-L407

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.Det.mem {Γ : Finset (G × G)} {l : List V4} {f : V4} (hf : f ∈ l) : Det Γ l f := by sorry
