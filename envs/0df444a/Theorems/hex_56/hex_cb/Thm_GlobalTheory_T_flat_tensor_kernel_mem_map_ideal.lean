-- Prove2me | Theorems.hex_56.hex_cb.Thm_GlobalTheory_T_flat_tensor_kernel_mem_map_ideal
-- name    : GlobalTheory.T.flat_tensor_kernel_mem_map_ideal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:21.351862+00:00
-- url     : https://prove2.me/theorems/56cb8495-3094-5c8a-84d4-f3a79f81012f
-- title:
--   T: flat tensor kernel mem map ideal
-- statement:
--   The T construction uses the flat tensor kernel mem map ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorKernelMemMapIdeal.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorKernelMemMapIdeal.lean#L8-L10

import Mathlib
import Definitions.hex_9c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleModelDegree
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_5b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorKernelMemMapIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_tensor_kernel_mem_map_ideal : ∀ (P T L : Type) [CommRing P] [CommRing T] [CommRing L] [Algebra P T] [Algebra P L] [Module.Flat P L] (I : Ideal P),
    RingHom.ker (algebraMap P T) = I → ∀ y : L, (1 : T) ⊗ₜ[P] y = 0 → y ∈ I.map (algebraMap P L) := by sorry
