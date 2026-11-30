-- Prove2me | Theorems.hex_7c.hex_90.Thm_GlobalTheory_HTW_pageWord_Mi_add_hi_le
-- name    : GlobalTheory.HTW.pageWord_Mi_add_hi_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:03.69852+00:00
-- url     : https://prove2.me/theorems/7c905924-085a-5fa7-a8ca-c2e330df2109
-- title:
--   HTW: page Word Mi add hi le
-- statement:
--   The HTW construction uses the page Word Mi add hi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeight.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeight.lean#L23-L32

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLeParametersPageHeightStatement
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOrStatement
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeight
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

theorem GlobalTheory.HTW.pageWord_Mi_add_hi_le {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG)
    (hR : Roomy L C) (i : ZMod (orderOf φ)) :
    (((pageWord L j ε τ φ).Mi i + (pageWord L j ε τ φ).hi i : ℕ) : ℝ) ≤ 2 * hPage L := by sorry
