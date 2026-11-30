-- Prove2me | Theorems.hex_6c.hex_05.Thm_GlobalTheory_T_howeDualityUpward_of_localThetaSplitPlaces
-- name    : GlobalTheory.T.howeDualityUpward_of_localThetaSplitPlaces
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:39:44.18681+00:00
-- url     : https://prove2.me/theorems/6c054842-9376-504a-9ed8-db856a4a5bb6
-- title:
--   T: howe Duality Upward of local Theta Split Places
-- statement:
--   The T construction uses the howe Duality Upward of local Theta Split Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityUpwardOfLocalThetaSplitPlacesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityUpwardOfLocalThetaSplitPlacesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlaces
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_b7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.howeDualityUpward_of_localThetaSplitPlaces : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.HoweUp N A i := by sorry
