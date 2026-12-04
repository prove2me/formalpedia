-- Prove2me | Theorems.hex_6e.hex_d9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_DefiniteUnitary_csum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.DefiniteUnitary.csum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:55.269538+00:00
-- url     : https://prove2.me/theorems/6ed9b60e-45e7-5c73-9f3e-3a2e20346e95
-- title:
--   Definite Unitary: csum
-- statement:
--   The Definite Unitary construction uses the csum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L98-L103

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.DefiniteUnitary.csum (h : DefiniteUnitary A) :
    (∀ t g (f f' : (A.MtildeCSD t).Forms), (A.MtildeCSD t).csum (A.leftGroupActionRight t g f : _ → _) (A.leftGroupActionRight t g f' : _ → _) =
      (A.MtildeCSD t).csum (f : _ → _) (f' : _ → _)) ∧
    ∀ i t g (f f' : (A.MtCSD i t).Forms), (A.MtCSD i t).csum (A.leftGroupActionLift i t g f : _ → _) (A.leftGroupActionLift i t g f' : _ → _) =
      (A.MtCSD i t).csum (f : _ → _) (f' : _ → _) := by sorry
