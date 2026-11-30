-- Prove2me | Theorems.hex_97.hex_72.Thm_GlobalTheory_KZ_ES_RootGal_pow_apply_eq_of_fix_pow
-- name    : GlobalTheory.KZ.ES.RootGal.pow_apply_eq_of_fix_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:49.200309+00:00
-- url     : https://prove2.me/theorems/9772c80d-234a-56a4-8772-4f1b59c8dc82
-- title:
--   Root Gal: pow apply eq of fix pow
-- statement:
--   The Root Gal construction uses the pow apply eq of fix pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L69-L85

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal

theorem GlobalTheory.KZ.ES.RootGal.pow_apply_eq_of_fix_pow {F E : Type} [Field F] [Field E] [Algebra F E] (m : ℕ)
    (hμ : ∀ z : E, z ^ m = 1 → z ∈ (algebraMap F E).range) (ρ : E ≃ₐ[F] E) (y : E) (hy : ρ (y ^ m) = y ^ m) :
    (ρ ^ m) y = y := by sorry
