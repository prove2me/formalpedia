-- Prove2me | Theorems.hex_c7.hex_f6.Thm_GlobalTheory_EquivHomIrr_tensor_eq_of_coord_contract
-- name    : GlobalTheory.EquivHomIrr.tensor_eq_of_coord_contract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:43:40.049044+00:00
-- url     : https://prove2.me/theorems/c7f64607-d469-5727-a729-d7911525c62f
-- title:
--   Equiv Hom Irr: tensor eq of coord contract
-- statement:
--   The Equiv Hom Irr construction uses the tensor eq of coord contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EquivariantHomMultiplicityFreeIrreducible.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EquivariantHomMultiplicityFreeIrreducible.lean#L8-L22

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EquivariantHomMultiplicityFreeIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.EquivHomIrr

theorem GlobalTheory.EquivHomIrr.tensor_eq_of_coord_contract {A B ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : Module.Basis ι ℂ B) (x y : A ⊗[ℂ] B)
    (h : ∀ i, TensorProduct.rid ℂ A (LinearMap.lTensor A (b.coord i) x)
      = TensorProduct.rid ℂ A (LinearMap.lTensor A (b.coord i) y)) : x = y := by sorry
