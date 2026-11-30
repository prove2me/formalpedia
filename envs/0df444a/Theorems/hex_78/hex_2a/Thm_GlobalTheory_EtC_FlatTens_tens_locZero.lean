-- Prove2me | Theorems.hex_78.hex_2a.Thm_GlobalTheory_EtC_FlatTens_tens_locZero
-- name    : GlobalTheory.EtC.FlatTens.tens_locZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:52.368127+00:00
-- url     : https://prove2.me/theorems/782abed5-42cb-5479-8cad-137cca14286a
-- title:
--   Flat Tens: tens loc Zero
-- statement:
--   The Flat Tens construction uses the tens loc Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L317-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L317-L338

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.FlatTens.tens_locZero {ι : Type} {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : ∀ i, A i ⟶ M i)
    (g : ∀ i, B i ⟶ N i)
    (hfs : ∀ i (U : Scheme.{0}) (y : (M i).obj (op U)), Loc U fun V k => ∃ x, ((f i).app (op V)).hom x = ((M i).map k.op).hom y)
    (hgs : ∀ i (U : Scheme.{0}) (y : (N i).obj (op U)), Loc U fun V k => ∃ x, ((g i).app (op V)).hom x = ((N i).map k.op).hom y)
    (hfi : ∀ i (U : Scheme.{0}) (x : (A i).obj (op U)), ((f i).app (op U)).hom x = 0 → x ∈ locZero (A i) U)
    (hgi : ∀ i (U : Scheme.{0}) (x : (B i).obj (op U)), ((g i).app (op U)).hom x = 0 → x ∈ locZero (B i) U)
    (U : Scheme.{0}) (x : (tensP A B).obj (op U)) (hx : ((tensMap f g).app (op U)).hom x = 0) :
    x ∈ locZero (tensP A B) U := by sorry
