-- Prove2me | Theorems.hex_5e.hex_db.Thm_GlobalTheory_T_twistedDualOrbitPageWord_nonThick_size_bounds
-- name    : GlobalTheory.T.twistedDualOrbitPageWord_nonThick_size_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:54:49.587924+00:00
-- url     : https://prove2.me/theorems/5edb7622-4e94-5207-ba5d-6259f1780416
-- title:
--   T: twisted Dual Orbit Page Word non Thick size bounds
-- statement:
--   The T construction uses the twisted Dual Orbit Page Word non Thick size bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordNonThickSizeBoundsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordNonThickSizeBoundsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordNonThickSizeBounds
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordNonThickSizeBoundsStatement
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

theorem GlobalTheory.T.twistedDualOrbitPageWord_nonThick_size_bounds : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → ∀ i, ¬ (pageWord L j ε τ φ).thick i → ∃ s : ℝ, L.sc.w'' D.R.n ≤ s ∧ s ≤ (wMax D : ℝ) ∧ s ≤ 8 / 5 * L.sc.b' ∧ |(((pageWord L j ε τ φ).sz i : ℤ) : ℝ) - s| ≤ ((D.R.t : ℝ) + 1) / 2 := by sorry
