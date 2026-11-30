-- Prove2me | Theorems.hex_8b.hex_56.Thm_GlobalTheory_HTW_pageWord_T1_and_J1_mem_window_of_roomy
-- name    : GlobalTheory.HTW.pageWord_T1_and_J1_mem_window_of_roomy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:02.129783+00:00
-- url     : https://prove2.me/theorems/8b5621f0-6fd5-562a-9139-8a2bda0c7127
-- title:
--   HTW: page Word T1 and J1 mem window of roomy
-- statement:
--   The HTW construction uses the page Word T1 and J1 mem window of roomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordJumpsInWindows.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordJumpsInWindows.lean#L12-L20

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_0f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsMemWindowsStatement
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpsMemBoxNegMHStatement
import Definitions.hex_b8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.pageWord_T1_and_J1_mem_window_of_roomy : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T1 ∧ ∀ i, ∀ u ∈ (pageWord L j ε τ φ).J1 i, -((pageWord L j ε τ φ).Mi i : ℤ) ≤ u ∧ u ≤ (pageWord L j ε τ φ).hi i := by sorry
