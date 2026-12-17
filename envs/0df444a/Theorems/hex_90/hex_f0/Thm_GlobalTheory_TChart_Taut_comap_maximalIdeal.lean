-- Prove2me | Theorems.hex_90.hex_f0.Thm_GlobalTheory_TChart_Taut_comap_maximalIdeal
-- name    : GlobalTheory.TChart.Taut.comap_maximalIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:10.313375+00:00
-- url     : https://prove2.me/theorems/90f00a3c-920b-5e76-9e29-01dac0111618
-- title:
--   Taut: comap maximal Ideal
-- statement:
--   The Taut construction uses the comap maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L26-L28

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsComplAtPowerSeriesC
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : GlobalTheory.LocM.InvFun ℤ}

theorem GlobalTheory.TChart.Taut.comap_maximalIdeal (C : Taut ζ g n φ) : (maximalIdeal C.R).comap C.iw = maximalIdeal C.W := by sorry
