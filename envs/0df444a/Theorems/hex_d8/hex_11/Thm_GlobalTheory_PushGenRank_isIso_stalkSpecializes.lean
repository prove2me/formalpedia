-- Prove2me | Theorems.hex_d8.hex_11.Thm_GlobalTheory_PushGenRank_isIso_stalkSpecializes
-- name    : GlobalTheory.PushGenRank.isIso_stalkSpecializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:07:12.678482+00:00
-- url     : https://prove2.me/theorems/d811a0f5-3ee2-5075-8180-d268e4e5b4c0
-- title:
--   Push Gen Rank: is Iso stalk Specializes
-- statement:
--   The Push Gen Rank construction uses the is Iso stalk Specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenRankPushforwardAmpleTwist.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenRankPushforwardAmpleTwist.lean#L19-L23

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_2f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGenericStatement
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
import Definitions.hex_f0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PushGenRank

theorem GlobalTheory.PushGenRank.isIso_stalkSpecializes {X : Scheme.{0}} {x y : X} (h : x ⤳ y) (e : x = y) :
    IsIso (X.presheaf.stalkSpecializes h) := by sorry
