-- Prove2me | Theorems.hex_89.hex_a3.Thm_GlobalTheory_TorsionCount_map_mem_of_mem_smul_top
-- name    : GlobalTheory.TorsionCount.map_mem_of_mem_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:46.0856+00:00
-- url     : https://prove2.me/theorems/89a3703c-2d2c-4557-858e-9d584793a74e
-- title:
--   Torsion Count: map mem of mem smul top
-- statement:
--   The Torsion Count construction uses the map mem of mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCardTorsionQuotSmulTopLePowFinrank.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCardTorsionQuotSmulTopLePowFinrank.lean#L56-L60

import Mathlib
import Definitions.hex_04.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorsionCount
variable {R : Type} [CommRing R] [IsDedekindDomain R]
variable {M : Type} [AddCommGroup M] [Module R M]
omit [IsDedekindDomain R]

theorem GlobalTheory.TorsionCount.map_mem_of_mem_smul_top {S : Type} [CommRing S] {N : Type} [AddCommGroup N] [Module S N]
    (J : Ideal S) (φ : N →ₗ[S] S) {z : N} (hz : z ∈ J • (⊤ : Submodule S N)) : φ z ∈ J := by sorry
