-- Prove2me | Theorems.hex_af.hex_3d.Thm_KummersLemma_natDegree_poly
-- name    : KummersLemma.natDegree_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:32:56.740602+00:00
-- url     : https://prove2.me/theorems/af3d1f1a-4630-451e-84d6-f08d85ff28fa
-- title:
--   Kummers Lemma: nat Degree poly
-- statement:
--   The Kummers Lemma construction uses the nat Degree poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/KummersLemma/Field.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/KummersLemma/Field.lean#L85-L88

module
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Definitions.hex_38.hex_fe.Def_FltRegular_NumberTheory_Unramified
public import Definitions.hex_77.hex_f7.Def_FltRegular_NumberTheory_KummersLemma_Field
set_option autoImplicit false
@[expose] public section
public section
open scoped NumberField
attribute [local implicit_reducible] integralClosure NumberField.RingOfIntegers
variable {K : Type*} {p : ℕ} [hpri : Fact p.Prime] [Field K] [NumberField K] (hp : p ≠ 2)
variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)
variable (u : (𝓞 K)ˣ)
  (hcong : (hζ.toInteger - 1 : 𝓞 K) ^ p ∣ (↑u : 𝓞 K) - 1) (hu : ∀ v : K, v ^ p ≠ u)
open Polynomial IsCyclotomicExtension.Rat
open KummersLemma
variable [IsCyclotomicExtension {p} ℚ K]

theorem KummersLemma.natDegree_poly : natDegree (poly hp hζ u hcong) = p := by sorry
