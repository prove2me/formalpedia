-- Prove2me | Theorems.hex_a4.hex_72.Thm_GlobalTheory_KumVal_exists_inert_moves_root
-- name    : GlobalTheory.KumVal.exists_inert_moves_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:27.916085+00:00
-- url     : https://prove2.me/theorems/a472fc7f-d301-5e3f-8701-bb5c5fce2b3d
-- title:
--   Kum Val: exists inert moves root
-- statement:
--   The Kum Val construction uses the exists inert moves root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L150-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L150-L204

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGalois
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KumVal

theorem GlobalTheory.KumVal.exists_inert_moves_root (W K F : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K] [CharZero K]
    [Algebra W K] [IsFractionRing W K] [Field F] [Algebra K F] [IsAlgClosure K F] [Algebra W F] [IsScalarTower W K F]
    (O : ValuationSubring F) (h1 : ∀ w : W, algebraMap W F w ∈ O)
    (h2 : ∀ w ∈ IsLocalRing.maximalIdeal W, algebraMap W F w ∈ O.nonunits) (ϖ : W) (hϖ : Irreducible ϖ) (l : ℕ)
    (hl : l ≠ 0) (ζ π : F) (hζ : IsPrimitiveRoot ζ l) (hπ : π ^ l = algebraMap W F ϖ) :
    ∃ (σ : F ≃ₐ[K] F) (ξ : F), Inert O σ ∧ IsPrimitiveRoot ξ l ∧ σ π = ξ * π := by sorry
