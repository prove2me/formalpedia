-- Prove2me | Theorems.hex_cc.hex_4a.Thm_GlobalTheory_CompanionTheory_RayFacts_rayRel_mono_powMod_anti
-- name    : GlobalTheory.CompanionTheory.RayFacts.rayRel_mono_powMod_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:12:12.765176+00:00
-- url     : https://prove2.me/theorems/cc4ad0c6-be3d-5cef-8c25-b8ee5d2393cd
-- title:
--   Ray Facts: ray Rel mono pow Mod anti
-- statement:
--   The Ray Facts construction uses the ray Rel mono pow Mod anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayRelAntitoneModulusAndPowMod.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayRelAntitoneModulusAndPowMod.lean#L8-L15

import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_e2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowMod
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

theorem GlobalTheory.CompanionTheory.RayFacts.rayRel_mono_powMod_anti (F : Type) [Field F] [NumberField F] :
    (∀ 𝔣 𝔣' I J : Ideal (𝓞 F), 𝔣' ≤ 𝔣 → RayRel F 𝔣' I J → RayRel F 𝔣 I J) ∧
    (∀ l n m : ℕ, n ≤ m → powMod F l m ≤ powMod F l n) := by sorry
