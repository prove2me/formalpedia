-- Prove2me | Theorems.hex_d9.hex_ca.Thm_GlobalTheory_RowTie_splitLift_of_pairLift
-- name    : GlobalTheory.RowTie.splitLift_of_pairLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:41.163691+00:00
-- url     : https://prove2.me/theorems/d9ca1642-2286-4e68-8429-36a4a827e0e5
-- title:
--   Row Tie: split Lift of pair Lift
-- statement:
--   The Row Tie construction uses the split Lift of pair Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitLiftOfPairLift.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitLiftOfPairLift.lean#L15-L17

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.splitLift_of_pairLift : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.ThetaExh.SplitLift N A i := by sorry
