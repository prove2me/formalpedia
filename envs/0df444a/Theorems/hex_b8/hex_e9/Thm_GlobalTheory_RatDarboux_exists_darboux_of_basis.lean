-- Prove2me | Theorems.hex_b8.hex_e9.Thm_GlobalTheory_RatDarboux_exists_darboux_of_basis
-- name    : GlobalTheory.RatDarboux.exists_darboux_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:40:10.570117+00:00
-- url     : https://prove2.me/theorems/b8e9cd81-7074-5f82-be75-d675e0940e4d
-- title:
--   Rat Darboux: exists darboux of basis
-- statement:
--   The Rat Darboux construction uses the exists darboux of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalDarbouxHermitianTensorAdeles.lean#L32-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalDarbouxHermitianTensorAdeles.lean#L32-L65

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatDarboux
open scoped TensorProduct
open Matrix Module GlobalTheory.WeilM
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem GlobalTheory.RatDarboux.exists_darboux_of_basis {R W κ : Type} [CommRing R] [Invertible (2 : R)] [AddCommGroup W] [Module R W]
    [Fintype κ] (B : LinearMap.BilinForm R W) (b : Basis (κ ⊕ κ) R W)
    (h11 : ∀ i j, B (b (.inl i)) (b (.inl j)) = 0) (h22 : ∀ i j, B (b (.inr i)) (b (.inr j)) = 0)
    (h12 : ∀ i, B (b (.inl i)) (b (.inr i)) = 1) (h12' : ∀ i j, i ≠ j → B (b (.inl i)) (b (.inr j)) = 0)
    (h21 : ∀ i, B (b (.inr i)) (b (.inl i)) = -1) (h21' : ∀ i j, i ≠ j → B (b (.inr i)) (b (.inl j)) = 0) :
    ∃ co : Darboux (fun x y => B x y) κ,
      ∀ w, co.e w = (fun k => b.repr w (.inl k), fun k => b.repr w (.inr k)) := by sorry
