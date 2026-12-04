-- Prove2me | Theorems.hex_6f.hex_d7.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat___eq_45dbe5b08f04
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat___eq_45dbe5b08f04
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:36.873328+00:00
-- url     : https://prove2.me/theorems/6fd714a2-b24d-5ca4-b0f1-585ff9927345
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Column Data Laws Row Dat   eq 45dbe5b08f04: P2 M Global Theory Indefinite Row Side Full Hecke Column Data Laws Row Dat   eq 45dbe5b08f04
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Column Data Laws Row Dat   eq 45dbe5b08f04 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Column Data Laws Row Dat   eq 45dbe5b08f04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ColumnDataLaws.lean#L128-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ColumnDataLaws.lean#L128-L128

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat
variable {T : CoreJ D} {i : Fin D.R.m} (Y : RowDat T G i)
omit [Group G] [Fintype G]

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat___eq_45dbe5b08f04 : Y.σ = T.σ₀ := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«ColumnDataLaws».«RowDat».«σ_eq» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat___eq_45dbe5b08f04
