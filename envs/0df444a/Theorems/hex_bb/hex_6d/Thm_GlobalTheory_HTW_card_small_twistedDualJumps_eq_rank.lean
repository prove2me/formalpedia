-- Prove2me | Theorems.hex_bb.hex_6d.Thm_GlobalTheory_HTW_card_small_twistedDualJumps_eq_rank
-- name    : GlobalTheory.HTW.card_small_twistedDualJumps_eq_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:40:36.148134+00:00
-- url     : https://prove2.me/theorems/bb6d195c-3bd0-55d6-98cf-5e6da71eaedd
-- title:
--   HTW: card small twisted Dual Jumps eq rank
-- statement:
--   The HTW construction uses the card small twisted Dual Jumps eq rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L61-L82

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem GlobalTheory.HTW.card_small_twistedDualJumps_eq_rank {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool) (η : ℝ)
    (hv : ∀ i, 0 ≤ P.v i) (hb : ∀ i, |((P.b i - P.e j : ℚ) : ℝ)| ≤ η)
    (hs : ((⌊η⌋₊ + R.t + 2 : ℕ) : ℤ) < szT P j s) :
    ((jT2 P j s).filter fun u : ℤ => |u| ≤ ((⌊η⌋₊ + R.t + 2 : ℕ) : ℤ)).card = R.m := by sorry
