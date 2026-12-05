-- Prove2me | Theorems.hex_8f.hex_61.Thm_GlobalTheory_CompanionTheory_RayFacts_absNorm_modEq_of_rayRel_powMod
-- name    : GlobalTheory.CompanionTheory.RayFacts.absNorm_modEq_of_rayRel_powMod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:46:31.651524+00:00
-- url     : https://prove2.me/theorems/8f61e711-9f3b-54c2-a275-c21b03ffbd2f
-- title:
--   Ray Facts: abs Norm mod Eq of ray Rel pow Mod
-- statement:
--   The Ray Facts construction uses the abs Norm mod Eq of ray Rel pow Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormModEqOfRayRelPowMod.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormModEqOfRayRelPowMod.lean#L27-L39

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_eb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulus
import Definitions.hex_68.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClass
import Definitions.hex_e7.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormModEqOfRayRelPowMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RayFacts

theorem GlobalTheory.CompanionTheory.RayFacts.absNorm_modEq_of_rayRel_powMod : ∀ (F : Type) [Field F] [NumberField F] (l m : ℕ) (I J : Ideal (𝓞 F)),
    RayRel F (powMod F l m) I J → Ideal.absNorm I ≡ Ideal.absNorm J [MOD l ^ m] := by sorry
