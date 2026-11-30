-- Prove2me | Theorems.hex_55.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_sum_9c9fe4ae8fa8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_sum_9c9fe4ae8fa8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:40.948794+00:00
-- url     : https://prove2.me/theorems/5527e509-8e1e-54c6-83d0-e8da60523168
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos sum 9c9fe4ae8fa8: P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos sum 9c9fe4ae8fa8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos sum 9c9fe4ae8fa8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos sum 9c9fe4ae8fa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L215-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L215-L221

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_sum_9c9fe4ae8fa8 {r : ℕ} (hr : 0 < r) {u : Fin r → F} (hu : ∀ i, TotPos F (u i)) {t : Fin r → ℚ} (ht : ∀ i, 0 < t i) :
    TotPos F (∑ i, (t i : F) * u i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«totPos_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_sum_9c9fe4ae8fa8
