-- Prove2me | Theorems.hex_67.hex_a9.Thm_PositivityTheory_Xgf_OntoKer_trHom_left
-- name    : PositivityTheory.Xgf.OntoKer.trHom_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:38:47.490662+00:00
-- url     : https://prove2.me/theorems/67a9fa37-f6e1-4914-b92c-ba0e46d5b46a
-- title:
--   Onto Ker: tr Hom left
-- statement:
--   The Onto Ker construction uses the tr Hom left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L21-L24

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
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

theorem PositivityTheory.Xgf.OntoKer.trHom_left {S X : Scheme.{0}} {G : Over S} [GrpObj G] {a b : X ⟶ S} (h : a = b) (x : Over.mk a ⟶ G) :
    (trHom h x).left = x.left := by sorry
