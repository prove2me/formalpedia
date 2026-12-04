-- Prove2me | Theorems.hex_d0.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_isUnitaryAt_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.isUnitaryAt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:50.834233+00:00
-- url     : https://prove2.me/theorems/d083fb72-274c-5d4a-a334-7f544dcd72d5
-- title:
--   Definite Unitary Action: is Unitary At iff
-- statement:
--   The Definite Unitary Action construction uses the is Unitary At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L54-L57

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.isUnitaryAt_iff (h : ∀ a, σ (star a) = starRingEnd ℂ (σ a)) {G : Type} [Group G] (r : Representation K G S.Forms) :
    IsUnitaryAt S σ r ↔ ∀ (g : G) (f f' : S.Forms),
      S.csum (r g f : S.Cl → S.V) (r g f' : S.Cl → S.V) = S.csum (f : S.Cl → S.V) (f' : S.Cl → S.V) := by sorry
