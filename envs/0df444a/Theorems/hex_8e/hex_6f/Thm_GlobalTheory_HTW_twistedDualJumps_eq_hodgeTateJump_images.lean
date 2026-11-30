-- Prove2me | Theorems.hex_8e.hex_6f.Thm_GlobalTheory_HTW_twistedDualJumps_eq_hodgeTateJump_images
-- name    : GlobalTheory.HTW.twistedDualJumps_eq_hodgeTateJump_images
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:39:41.865547+00:00
-- url     : https://prove2.me/theorems/8e6f53ae-09a6-5247-a2cc-5a95e2fc665b
-- title:
--   HTW: twisted Dual Jumps eq hodge Tate Jump images
-- statement:
--   The HTW construction uses the twisted Dual Jumps eq hodge Tate Jump images property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L19-L28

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
variable {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool)

theorem GlobalTheory.HTW.twistedDualJumps_eq_hodgeTateJump_images : jT2 P j s =
    (Finset.univ : Finset (Fin (R.k - 1))).val.map (fun i => twistedJump P j s ⌊P.v i⌋) +
      (Finset.univ : Finset (Fin R.m)).val.map (fun i => twistedJump P j s (-⌊P.b i⌋)) := by sorry
