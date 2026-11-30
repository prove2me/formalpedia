-- Prove2me | Theorems.hex_d5.hex_08.Thm_GlobalTheory_Published_SiegelKlingenDeligneRibet_exists_values
-- name    : GlobalTheory.Published.SiegelKlingenDeligneRibet.exists_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:46.222319+00:00
-- url     : https://prove2.me/theorems/d5081f87-932e-53df-9cdc-ef3ad19b41f4
-- title:
--   Siegel Klingen Deligne Ribet: exists values
-- statement:
--   The Siegel Klingen Deligne Ribet construction uses the exists values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L161-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L161-L170

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.Published
open GlobalTheory.RayZeta

theorem GlobalTheory.Published.SiegelKlingenDeligneRibet.exists_values (h : SiegelKlingenDeligneRibet) (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] (l : ℕ) [hl : Fact l.Prime] {n : ℕ} (hn : 1 ≤ n) {ε : Ideal (𝓞 F) → ℚ} (hε : IsRayFun (powMod F l n) ε)
    (hZ : ∀ I, CoprimeTo F (powMod F l n) I → InZl l (ε I)) {𝔠 : Ideal (𝓞 F)} (hc : CoprimeTo F (powMod F l n) 𝔠) {k : ℕ}
    (hk : 1 ≤ k) : ∃ r r' : ℚ, IsRayValue (powMod F l n) ε k r ∧ IsRayValue (powMod F l n) (translate 𝔠 ε) k r' ∧
      InZl l (r - (Ideal.absNorm 𝔠 : ℚ) ^ k * r') := by sorry
