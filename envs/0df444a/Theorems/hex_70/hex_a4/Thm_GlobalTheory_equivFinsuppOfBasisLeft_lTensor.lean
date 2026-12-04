-- Prove2me | Theorems.hex_70.hex_a4.Thm_GlobalTheory_equivFinsuppOfBasisLeft_lTensor
-- name    : GlobalTheory.equivFinsuppOfBasisLeft_lTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:29.802977+00:00
-- url     : https://prove2.me/theorems/70a457dd-b496-561c-8ef3-5167f16a98b1
-- title:
--   Global Theory: equiv Finsupp Of Basis Left l Tensor
-- statement:
--   The Global Theory construction uses the equiv Finsupp Of Basis Left l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelesCmFieldEqZeroOfComponents.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelesCmFieldEqZeroOfComponents.lean#L11-L20

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelesCmFieldEqZeroOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
open GlobalTheory
open Classical

theorem GlobalTheory.equivFinsuppOfBasisLeft_lTensor {K M N N' ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N'] [DecidableEq ι]
    (b : Module.Basis ι K M) (f : N →ₗ[K] N') (x : M ⊗[K] N) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (LinearMap.lTensor M f x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by sorry
