-- Prove2me | Theorems.hex_b6.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:50.091998+00:00
-- url     : https://prove2.me/theorems/b61f0097-fd06-57c9-9279-41ac5a7969c9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists unit d307fbfdb063: P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists unit d307fbfdb063
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists unit d307fbfdb063 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists unit d307fbfdb063 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L106-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L106-L117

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063 [IsTotallyReal F] {𝔣 𝔟 : Ideal (𝓞 F)} {ξ ξ' : 𝓞 F} (h : RayPoint 𝔣 𝔟 ξ) (h' : RayPoint 𝔣 𝔟 ξ')
    (e : Ideal.span {ξ} = Ideal.span {ξ'}) : ∃ u ∈ congUnits 𝔣, ξ' = (u : 𝓞 F) * ξ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«RayPoint».«exists_unit» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063
