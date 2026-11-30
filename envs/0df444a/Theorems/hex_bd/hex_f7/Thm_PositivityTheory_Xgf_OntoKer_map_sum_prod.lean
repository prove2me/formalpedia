-- Prove2me | Theorems.hex_bd.hex_f7.Thm_PositivityTheory_Xgf_OntoKer_map_sum_prod
-- name    : PositivityTheory.Xgf.OntoKer.map_sum_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:36:00.29381+00:00
-- url     : https://prove2.me/theorems/bdf7c211-db02-5346-aacf-3e7ca8c4cd58
-- title:
--   Onto Ker: map sum prod
-- statement:
--   The Onto Ker construction uses the map sum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L26-L31

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer

theorem PositivityTheory.Xgf.OntoKer.map_sum_prod {V M : Type} [AddCommGroup V] [Group M] (e : V → M) (he : ∀ z w, e (z + w) = e z * e w) {n : ℕ}
    (v : Fin n → V) : e (∑ k, v k) = (List.ofFn fun k => e (v k)).prod := by sorry
