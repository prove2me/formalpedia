-- Prove2me | Theorems.hex_71.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OpenModelSections_Model_incl_over
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.OpenModelSections.Model.incl_over
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T17:15:03.216329+00:00
-- url     : https://prove2.me/theorems/71aa6ece-b57a-4b7e-9835-df7c582a3b8c
-- title:
--   Model: incl over
-- statement:
--   The Model construction uses the incl over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/OpenModelSections.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/OpenModelSections.lean#L89-L90

import Mathlib
import Definitions.hex_d8.hex_bc.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CoefficientFieldBaseChange
import Definitions.hex_16.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_OpenModelSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OpenModelSections
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientFieldBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open GlobalTheory.IndefiniteRowSideFullHecke.OpenModelSections.Model
variable {D : Datum H} {l : Level H} {X₀ : Scheme.{0}} {str : X₀ ⟶ Sp (KA l)}
  {univ : Obj D l (baseKA l) str} {F₀ : IntermediateField ℚ ℂ} {h : IsCoeffField l F₀}
  {O : Type} [CommRing O] {φ : O →+* F₀} (m : Model univ h φ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.OpenModelSections.Model.incl_over : m.incl ≫ m.s = baseChangeStr str h ≫ spMap φ := by sorry
