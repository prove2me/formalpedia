-- Prove2me | Theorems.hex_83.hex_d0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_rows_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.rows_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:45.952547+00:00
-- url     : https://prove2.me/theorems/83d09a67-e3ef-5df4-a741-401ec573e795
-- title:
--   Definite Unitary Action: rows iff
-- statement:
--   The Definite Unitary Action construction uses the rows iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L105-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L105-L120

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.rows_iff (R : RealDat D A Ks) (F : Face D A) (h : R.Char F) :
    IsUnitaryRep R.gE ↔ ∀ (g : G), ∀ x ∈ R.EEat R.triv, ∀ y ∈ R.EEat R.triv,
      Formalism.IndefR.Mult.ipM (R.MY 0) R.ν0 R.fd0
                (Formalism.IndefR.Mult.postOn _ (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) x)
                (Formalism.IndefR.Mult.postOn _ (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) y) =
        Formalism.IndefR.Mult.ipM (R.MY 0) R.ν0 R.fd0 x y := by sorry
