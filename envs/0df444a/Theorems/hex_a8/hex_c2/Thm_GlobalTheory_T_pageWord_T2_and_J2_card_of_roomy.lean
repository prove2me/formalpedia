-- Prove2me | Theorems.hex_a8.hex_c2.Thm_GlobalTheory_T_pageWord_T2_and_J2_card_of_roomy
-- name    : GlobalTheory.T.pageWord_T2_and_J2_card_of_roomy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:45:48.722133+00:00
-- url     : https://prove2.me/theorems/a8c295e6-34b8-5a19-9e00-46220f3a5a74
-- title:
--   T: page Word T2 and J2 card of roomy
-- statement:
--   The T construction uses the page Word T2 and J2 card of roomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordSmallJumpsCardStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordSmallJumpsCardStatement.lean#L8-L9

import Mathlib
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCard
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCardStatement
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

theorem GlobalTheory.T.pageWord_T2_and_J2_card_of_roomy : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T2 ∧ ∀ i, ((pageWord L j ε τ φ).J2 i).card = D.R.r ∧ (((pageWord L j ε τ φ).J2 i).filter fun u : ℤ => |u| ≤ (etaHat L : ℤ)).card = D.R.m := by sorry
