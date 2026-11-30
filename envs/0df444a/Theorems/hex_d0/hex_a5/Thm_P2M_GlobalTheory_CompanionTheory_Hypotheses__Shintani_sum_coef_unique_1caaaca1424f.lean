-- Prove2me | Theorems.hex_d0.hex_a5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_sum_coef_unique_1caaaca1424f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_sum_coef_unique_1caaaca1424f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:39.712061+00:00
-- url     : https://prove2.me/theorems/d0a5c02b-bd34-5501-92dc-3dc375cf330f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani sum coef unique 1caaaca1424f: P2 M Global Theory Companion Theory Hypotheses  Shintani sum coef unique 1caaaca1424f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani sum coef unique 1caaaca1424f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani sum coef unique 1caaaca1424f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L189-L194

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_sum_coef_unique_1caaaca1424f {r : ℕ} {u : Fin r → F} (h : LinearIndependent ℚ u) {t s : Fin r → ℚ}
    (e : ∑ i, (t i : F) * u i = ∑ i, (s i : F) * u i) : t = s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«sum_coef_unique» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_sum_coef_unique_1caaaca1424f
