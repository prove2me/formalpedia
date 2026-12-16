-- Prove2me | Theorems.hex_51.hex_5b.Thm_GlobalTheory_LKTrip_HTGroup_sum_finrank_Fw_eq_finrank_Kq
-- name    : GlobalTheory.LKTrip.HTGroup.sum_finrank_Fw_eq_finrank_Kq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:01.412777+00:00
-- url     : https://prove2.me/theorems/515b49e1-73af-5453-aa09-2a9ee0d918f1
-- title:
--   HTGroup: sum finrank Fw eq finrank Kq
-- statement:
--   The HTGroup construction uses the sum finrank Fw eq finrank Kq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivExtendingPadicAlgCl.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivExtendingPadicAlgCl.lean#L18-L53

import Mathlib
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open GlobalTheory GlobalTheory.LKTrip

theorem GlobalTheory.LKTrip.HTGroup.sum_finrank_Fw_eq_finrank_Kq {p : ℕ} [Fact p.Prime] (G : HTGroup p) :
    ∑ w : Fin G.m, Module.finrank ℚ_[p] (G.Fw w) = Module.finrank G.Kq G.F := by sorry
