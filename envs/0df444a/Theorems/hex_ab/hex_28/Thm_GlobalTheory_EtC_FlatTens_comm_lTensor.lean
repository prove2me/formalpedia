-- Prove2me | Theorems.hex_ab.hex_28.Thm_GlobalTheory_EtC_FlatTens_comm_lTensor
-- name    : GlobalTheory.EtC.FlatTens.comm_lTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:53.328545+00:00
-- url     : https://prove2.me/theorems/ab2896d5-8d15-502e-af4a-072391181af6
-- title:
--   Flat Tens: comm l Tensor
-- statement:
--   The Flat Tens construction uses the comm l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L156-L162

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
open TensorProduct LinearMap

theorem GlobalTheory.EtC.FlatTens.comm_lTensor {S M N N' : Type*} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N'] (h : N →ₗ[S] N') (z : M ⊗[S] N) :
    TensorProduct.comm S M N' (lTensor M h z) = rTensor M h (TensorProduct.comm S M N z) := by sorry
