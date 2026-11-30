-- Prove2me | Theorems.hex_8d.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:20.458129+00:00
-- url     : https://prove2.me/theorems/8d1d8873-df64-5e13-b164-1d8972337c55
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani class Summable 9a7878238456: P2 M Global Theory Companion Theory Hypotheses  Shintani class Summable 9a7878238456
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani class Summable 9a7878238456 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani class Summable 9a7878238456 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaRayClassSummable.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaRayClassSummable.lean#L23-L30

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_02.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456 : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 𝔞 𝔟 : Ideal (𝓞 F)) (J : Type) [Fintype J]
    (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r y v → ∀ s : ℂ, 1 < s.re →
      Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} => ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«classSummable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456
