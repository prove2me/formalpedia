-- Prove2me | Theorems.hex_94.hex_8e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryAtAllPlaces_pairAt_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces.pairAt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:43.79734+00:00
-- url     : https://prove2.me/theorems/948e42d0-3b08-5cb8-97f5-b0c1be9bc4ef
-- title:
--   Unitary At All Places: pair At eq
-- statement:
--   The Unitary At All Places construction uses the pair At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnitaryAtAllRows.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnitaryAtAllRows.lean#L36-L43

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitaryAtAllRows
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces.pairAt_eq (h : ∀ a, σ (star a) = starRingEnd ℂ (σ a)) (x y : S.V) : pairAt S σ x y = σ (S.pair x y) := by sorry
