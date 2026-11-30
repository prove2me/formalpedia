-- Prove2me | Theorems.hex_88.hex_c3.Thm_SumsDifferences_CoupledEntropy_entropy_eq_ent_of_subset
-- name    : SumsDifferences.CoupledEntropy.entropy_eq_ent_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:11:47.944467+00:00
-- url     : https://prove2.me/theorems/88c3069e-44a5-4b4e-933a-d64c15af1cc9
-- title:
--   Coupled Entropy: entropy eq ent of subset
-- statement:
--   The entropy can be computed over any finite superset of the support.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L89-L93
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L89-L93

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.entropy_eq_ent_of_subset {f : AddMonoidAlgebra ℝ G} {S : Finset G}
    (h : f.coeff.support ⊆ S) : entropy S (⇑f.coeff) = ent f := by sorry
