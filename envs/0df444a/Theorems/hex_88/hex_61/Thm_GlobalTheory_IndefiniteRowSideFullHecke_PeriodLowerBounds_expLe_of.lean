-- Prove2me | Theorems.hex_88.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLowerBounds_expLe_of
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds.expLe_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:48.792695+00:00
-- url     : https://prove2.me/theorems/8861d89b-2477-5bfa-8579-ad77b3275075
-- title:
--   Period Lower Bounds: exp Le of
-- statement:
--   The Period Lower Bounds construction uses the exp Le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PeriodLowerBounds.lean#L99-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PeriodLowerBounds.lean#L99-L148

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators

theorem GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds.expLe_of {D : D7} {L : SizeData₂ D} {X : ErrX D} {lev : LevelData D} {K : Consts} {c : ErrC} {C1 : ℝ}
    (hF : L.FDef) (hE : ErrDefs D L X lev K c) (hC : 2 * C1 ≤ c.g) : ExpLe L X C1 := by sorry
