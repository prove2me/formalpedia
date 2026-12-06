-- Prove2me | Theorems.hex_6e.hex_79.Thm_GlobalTheory_KumVal_exists_unit_of_inert_fixes
-- name    : GlobalTheory.KumVal.exists_unit_of_inert_fixes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:47.544588+00:00
-- url     : https://prove2.me/theorems/6e790349-663a-5e5d-9a01-38f5ab51eb1d
-- title:
--   Kum Val: exists unit of inert fixes
-- statement:
--   The Kum Val construction uses the exists unit of inert fixes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L206-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L206-L248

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

theorem GlobalTheory.KumVal.exists_unit_of_inert_fixes (W K Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K]
    [CharZero K] [Algebra W K] [IsFractionRing W K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (B : ValuationSubring Ω) (h1 : ∀ x : W, algebraMap K Ω (algebraMap W K x) ∈ B)
    (h2 : ∀ x ∈ IsLocalRing.maximalIdeal W, algebraMap K Ω (algebraMap W K x) ∈ B.nonunits)
    (N : ℕ) (hN : 0 < N) (hvN : B.valuation (N : Ω) = 1) (ζ : Ω) (hζ : IsPrimitiveRoot ζ N)
    (w : K) (θ : Ω) (hw : w ≠ 0) (hθ : θ ^ N = algebraMap K Ω w)
    (hfix : ∀ g : Ω ≃ₐ[K] Ω, Inert B g → g θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by sorry
