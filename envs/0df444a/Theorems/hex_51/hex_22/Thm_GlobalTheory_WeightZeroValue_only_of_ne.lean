-- Prove2me | Theorems.hex_51.hex_22.Thm_GlobalTheory_WeightZeroValue_only_of_ne
-- name    : GlobalTheory.WeightZeroValue.only_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:03.062375+00:00
-- url     : https://prove2.me/theorems/512220ad-43c4-50a4-8317-bdbe28143281
-- title:
--   Weight Zero Value: only of ne
-- statement:
--   The Weight Zero Value construction uses the only of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/WeightZeroSectionValueConjPoint.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/WeightZeroSectionValueConjPoint.lean#L69-L72

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
variable {R : Type} [CommRing R] {τ : E →+* ℂ}

theorem GlobalTheory.WeightZeroValue.only_of_ne (M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R) {ρ : E →+* ℂ} (h : ρ ≠ τ) :
    only τ M ρ = 1 := by sorry
