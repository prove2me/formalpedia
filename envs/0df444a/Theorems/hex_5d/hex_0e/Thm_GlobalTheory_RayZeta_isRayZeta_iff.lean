-- Prove2me | Theorems.hex_5d.hex_0e.Thm_GlobalTheory_RayZeta_isRayZeta_iff
-- name    : GlobalTheory.RayZeta.isRayZeta_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:21.754133+00:00
-- url     : https://prove2.me/theorems/5d0eca76-0088-5119-bdbe-66b941229fb8
-- title:
--   Ray Zeta: is Ray Zeta iff
-- statement:
--   The Ray Zeta construction uses the is Ray Zeta iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L136-L146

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
open GlobalTheory GlobalTheory.RayZeta
variable {K : Type} [Field K] [NumberField K] {𝔣 : Ideal (𝓞 K)}

theorem GlobalTheory.RayZeta.isRayZeta_iff {𝔞 : Ideal (𝓞 K)} {Z : ℂ → ℂ} : IsRayZeta 𝔣 𝔞 Z ↔ IsRayL 𝔣 (rayIndicator 𝔣 𝔞) Z := by sorry
