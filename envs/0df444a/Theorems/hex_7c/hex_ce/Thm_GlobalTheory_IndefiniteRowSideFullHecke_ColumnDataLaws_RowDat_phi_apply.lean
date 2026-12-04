-- Prove2me | Theorems.hex_7c.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat_phi_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat.phi_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:56:06.201204+00:00
-- url     : https://prove2.me/theorems/7cceb36d-4f1d-5c72-9935-441b5e457647
-- title:
--   Row Dat: phi apply
-- statement:
--   The Row Dat construction uses the phi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ColumnDataLaws.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ColumnDataLaws.lean#L152-L153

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat.phi_apply (cc : Y.U.Comp → ℂ) (f : Rul (T.Q.Xo ((i : ℕ) + 1)) Y.c') (x : GA D (Wc D i)) :
    Y.phi cc f x = cc (Y.dict x).1 * Y.mu x * rdU (Y.U' Y.σ') f (Y.dict x).1 (Y.dict x).2 := by sorry
