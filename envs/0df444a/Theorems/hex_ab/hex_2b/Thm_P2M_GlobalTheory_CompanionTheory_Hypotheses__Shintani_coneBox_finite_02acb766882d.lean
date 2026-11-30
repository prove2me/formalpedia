-- Prove2me | Theorems.hex_ab.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:56.739811+00:00
-- url     : https://prove2.me/theorems/ab2b2eae-ea4a-54aa-be39-c618503ae9c9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani cone Box finite 02acb766882d: P2 M Global Theory Companion Theory Hypotheses  Shintani cone Box finite 02acb766882d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani cone Box finite 02acb766882d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani cone Box finite 02acb766882d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L226-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L226-L240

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d (𝔣 𝔟 : Ideal (𝓞 F)) {r : ℕ} (w : Fin r → 𝓞 F) : (coneBox 𝔣 𝔟 w).Finite := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«coneBox_finite» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d
