-- Prove2me | Theorems.hex_56.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_eigSum_comp
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.eigSum_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:06.05006+00:00
-- url     : https://prove2.me/theorems/5608bd00-f71d-57d0-8c93-75631ff133b5
-- title:
--   Hecke Intertwiners Inert: eig Sum comp
-- statement:
--   The Hecke Intertwiners Inert construction uses the eig Sum comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/HeckeIntertwinersInert.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/HeckeIntertwinersInert.lean#L76-L89

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.eigSum_comp {V I J : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {op : I → Module.End ℂ V}
    (hc : Col.PairComm op) (φ : J → I) (C : (J → ℂ) → Prop) :
    Col.eigSum op (fun x => C fun j => x (φ j)) = Col.eigSum (fun j => op (φ j)) C := by sorry
