-- Prove2me | Theorems.hex_a3.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_RowAt_plain
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.RowAt.plain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:45.572491+00:00
-- url     : https://prove2.me/theorems/a3e5cd56-9cea-580e-9b8d-da459b282306
-- title:
--   Row At: plain
-- statement:
--   The Row At construction uses the plain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SublevelSplitting.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SublevelSplitting.lean#L84-L85

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type}
variable {G : Type} [Group G] [Fintype G] {Pl0 : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.RowAt.plain {R : RealDat D A Ks} (h : RowAt R) : RowPlainAt R := by sorry
