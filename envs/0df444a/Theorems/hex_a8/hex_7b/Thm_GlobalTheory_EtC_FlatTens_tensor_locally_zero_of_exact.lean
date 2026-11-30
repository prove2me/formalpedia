-- Prove2me | Theorems.hex_a8.hex_7b.Thm_GlobalTheory_EtC_FlatTens_tensor_locally_zero_of_exact
-- name    : GlobalTheory.EtC.FlatTens.tensor_locally_zero_of_exact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:52.282689+00:00
-- url     : https://prove2.me/theorems/a87bd570-6068-5752-b9a2-e80a9052711f
-- title:
--   Flat Tens: tensor locally zero of exact
-- statement:
--   The Flat Tens construction uses the tensor locally zero of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L217-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L217-L287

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

theorem GlobalTheory.EtC.FlatTens.tensor_locally_zero_of_exact {A B M N : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : A ⟶ M) (g : B ⟶ N)
    (hfs : ∀ (U : Scheme.{0}) (y : M.obj (op U)), Loc U fun V k => ∃ x, (f.app (op V)).hom x = (M.map k.op).hom y)
    (hgs : ∀ (U : Scheme.{0}) (y : N.obj (op U)), Loc U fun V k => ∃ x, (g.app (op V)).hom x = (N.map k.op).hom y)
    (hfi : ∀ (U : Scheme.{0}) (x : A.obj (op U)), (f.app (op U)).hom x = 0 → x ∈ locZero A U)
    (hgi : ∀ (U : Scheme.{0}) (x : B.obj (op U)), (g.app (op U)).hom x = 0 → x ∈ locZero B U)
    (U : Scheme.{0}) (y : A.obj (op U) ⊗[ULift.{1} R] B.obj (op U))
    (hy : TensorProduct.map (f.app (op U)).hom (g.app (op U)).hom y = 0) : y ∈ locZero2 A B U := by sorry
