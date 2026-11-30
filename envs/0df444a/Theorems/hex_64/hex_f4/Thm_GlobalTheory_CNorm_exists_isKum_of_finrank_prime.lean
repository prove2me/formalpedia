-- Prove2me | Theorems.hex_64.hex_f4.Thm_GlobalTheory_CNorm_exists_isKum_of_finrank_prime
-- name    : GlobalTheory.CNorm.exists_isKum_of_finrank_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:07:26.944797+00:00
-- url     : https://prove2.me/theorems/64f48c28-b3ba-489f-9cae-8e020a522897
-- title:
--   CNorm: exists is Kum of finrank prime
-- statement:
--   The CNorm construction uses the exists is Kum of finrank prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankPrimeOfIsPrimitiveRoot.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankPrimeOfIsPrimitiveRoot.lean#L14-L36

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNormsStatement
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemUnitsLocalKummerNormsOfBaseChangeNormStatement
import Definitions.hex_e8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankPrimeOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_isKum_of_finrank_prime (p : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (ζ : F) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hr : Module.finrank F E = p) :
    ∃ (δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ := by sorry
