-- Prove2me | Theorems.hex_c5.hex_e3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:56.957201+00:00
-- url     : https://prove2.me/theorems/c5e370ba-948e-5860-b3ef-06ffdfcaada8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point unit mul e8edb90811f3: P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point unit mul e8edb90811f3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point unit mul e8edb90811f3 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point unit mul e8edb90811f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L119-L127

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3 {𝔣 𝔟 : Ideal (𝓞 F)} {ξ : 𝓞 F} (h : RayPoint 𝔣 𝔟 ξ) {u : (𝓞 F)ˣ} (hu : u ∈ congUnits 𝔣) :
    RayPoint 𝔣 𝔟 ((u : 𝓞 F) * ξ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«RayPoint».«unit_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3
