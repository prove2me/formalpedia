-- Prove2me | Theorems.hex_74.hex_2f.Thm_SumsDifferences_ConverseAmplification_exists_translate_packing
-- name    : SumsDifferences.ConverseAmplification.exists_translate_packing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:44.707143+00:00
-- url     : https://prove2.me/theorems/742f9df4-d56f-4123-bbce-021fc0fde80a
-- title:
--   Converse Amplification: exists translate packing
-- statement:
--   **Maximal translate packing** (Lemma 2.2).  For finite `A` and nonempty `D` there is `T ⊆ A` whose
--   translates `t + D` are pairwise disjoint and such that every `a ∈ A` satisfies
--   `a − t ∈ D − D` for some `t ∈ T`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L76-L114
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L76-L114

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem SumsDifferences.ConverseAmplification.exists_translate_packing (A D : Finset G) (hD : D.Nonempty) :
    ∃ T ⊆ A, (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (t +ᵥ D) (t' +ᵥ D)) ∧
      ∀ a ∈ A, ∃ t ∈ T, a - t ∈ D - D := by sorry
