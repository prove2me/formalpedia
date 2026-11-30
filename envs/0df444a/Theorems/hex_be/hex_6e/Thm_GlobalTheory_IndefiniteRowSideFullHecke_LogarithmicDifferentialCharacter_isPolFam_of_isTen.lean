-- Prove2me | Theorems.hex_be.hex_6e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_isPolFam_of_isTen
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.isPolFam_of_isTen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:03.338341+00:00
-- url     : https://prove2.me/theorems/be6effb9-dadb-52ad-862a-0fd35785736e
-- title:
--   Logarithmic Differential Character: is Pol Fam of is Ten
-- statement:
--   The Logarithmic Differential Character construction uses the is Pol Fam of is Ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LinePeriodExponential.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LinePeriodExponential.lean#L86-L92

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
variable {R : Type} [CommRing R] {ω : R}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.isPolFam_of_isTen {C : Ell H R ω} {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H} (hh : IsKForm D ε h)
    {T : PAT H (Sp R)} (X : IsTen C D h T) : IsPolFam C T.t (⊤ : Submodule (𝓞 E) D.La) ε fun a => X.ten.tmul a.1 := by sorry
