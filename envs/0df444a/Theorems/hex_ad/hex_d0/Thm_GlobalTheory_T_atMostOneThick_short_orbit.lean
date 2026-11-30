-- Prove2me | Theorems.hex_ad.hex_d0.Thm_GlobalTheory_T_atMostOneThick_short_orbit
-- name    : GlobalTheory.T.atMostOneThick_short_orbit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:20:33.74705+00:00
-- url     : https://prove2.me/theorems/add05496-391b-4fba-a0ef-5eff2dd29d19
-- title:
--   T: at Most One Thick short orbit
-- statement:
--   The T construction uses the at Most One Thick short orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostOneThickShortOrbitStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostOneThickShortOrbitStatement.lean#L8-L9

import Mathlib
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbit
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.atMostOneThick_short_orbit : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), orderOf φ.2 ≤ 4 * H.Lw → ∀ a b : ZMod (orderOf φ), Thick H (letter τ φ a) → Thick H (letter τ φ b) → plc (letter τ φ a) = plc (letter τ φ b) := by sorry
