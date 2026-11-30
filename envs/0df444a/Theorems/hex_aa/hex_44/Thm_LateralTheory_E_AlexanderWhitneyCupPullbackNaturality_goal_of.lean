-- Prove2me | Theorems.hex_aa.hex_44.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_goal_of
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:17.555571+00:00
-- url     : https://prove2.me/theorems/aa44e4ae-4ba2-5e5a-bd50-d07ae0899328
-- title:
--   Alexander Whitney Cup Pullback Naturality: goal of
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L138-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L138-L164

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_1b.hex_b8.Thm_LateralTheory_E_D2_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.goal_of (h1 : LeafEvPull) (h2 : LeafCupAW) (h3 : LeafCupSpec) (h4 : LeafOneEx) (h5 : LeafOneUniq) (h6 : ChernClassExists)
    (h7 : ChernClassUnique) (h8 : LeafKumEx) (h9 : LeafKumUniq) : LateralTheory.E.D2.LeafA6nat := by sorry
