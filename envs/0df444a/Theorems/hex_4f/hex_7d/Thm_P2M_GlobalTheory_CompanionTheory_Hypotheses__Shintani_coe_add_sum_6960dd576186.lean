-- Prove2me | Theorems.hex_4f.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coe_add_sum_6960dd576186
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coe_add_sum_6960dd576186
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:55.738504+00:00
-- url     : https://prove2.me/theorems/4f7d33ee-7bc1-5b08-b564-a8f2c65269db
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani coe add sum 6960dd576186: P2 M Global Theory Companion Theory Hypotheses  Shintani coe add sum 6960dd576186
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani coe add sum 6960dd576186 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani coe add sum 6960dd576186 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L242-L247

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coe_add_sum_6960dd576186 {r : ℕ} (w : Fin r → 𝓞 F) {a : 𝓞 F} {t : Fin r → ℚ} (e : (a : F) = ∑ i, (t i : F) * (w i : F)) (m : Fin r → ℕ) :
    ((a + ∑ i, (m i : 𝓞 F) * w i : 𝓞 F) : F) = ∑ i, ((t i + m i : ℚ) : F) * (w i : F) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«coe_add_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coe_add_sum_6960dd576186
