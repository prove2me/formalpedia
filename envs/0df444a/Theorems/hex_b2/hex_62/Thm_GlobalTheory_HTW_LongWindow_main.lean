-- Prove2me | Theorems.hex_b2.hex_62.Thm_GlobalTheory_HTW_LongWindow_main
-- name    : GlobalTheory.HTW.LongWindow.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:53:03.76978+00:00
-- url     : https://prove2.me/theorems/b262f49c-2804-5622-9c74-84134dfa4c64
-- title:
--   Long Window: main
-- statement:
--   The Long Window construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean#L27-L54

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_ba.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostTwoThickInWindowLongOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.LongWindow
open Classical

theorem GlobalTheory.HTW.LongWindow.main : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), 4 * H.Lw < orderOf φ.2 →
    WindowTwo (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) H.Lw := by sorry
