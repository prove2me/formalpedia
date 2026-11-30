-- Prove2me | Theorems.hex_66.hex_e2.Thm_GlobalTheory_EtC_Pair_isTensor_of_compat_isIso
-- name    : GlobalTheory.EtC.Pair.isTensor_of_compat_isIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:55.960134+00:00
-- url     : https://prove2.me/theorems/66e29912-a491-541d-aeeb-c60b250d4280
-- title:
--   Pair: is Tensor of compat is Iso
-- statement:
--   The Pair construction uses the is Tensor of compat is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorOfCompatIsIsoTarget.lean#L11-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorOfCompatIsIsoTarget.lean#L11-L49

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorOfCompatIsIsoTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.Pair.isTensor_of_compat_isIso (R : Type) [CommRing R] {I J K K' : Cx R} (τ : Pair I J K) (ν : Pair I J K')
    (u : K ⟶ K') : IsIso u → τ.Compat ν (𝟙 I) (𝟙 J) u → τ.IsTensor → ν.IsTensor := by sorry
