-- Prove2me | Theorems.hex_cc.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_IsUnitaryRep_tw
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.IsUnitaryRep.tw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:53.90712+00:00
-- url     : https://prove2.me/theorems/cc69e04e-0fc7-58db-93d3-a8dd7e67bee5
-- title:
--   Is Unitary Rep: tw
-- statement:
--   The Is Unitary Rep construction uses the tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L94-L96

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.IsUnitaryRep.tw {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ G H}
    (h : IsUnitaryRep ρ) (s : Bool) : IsUnitaryRep (Tw.rep s ρ) := by sorry
