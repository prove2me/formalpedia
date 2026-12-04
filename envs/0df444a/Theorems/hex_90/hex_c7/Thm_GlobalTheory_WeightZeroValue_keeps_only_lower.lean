-- Prove2me | Theorems.hex_90.hex_c7.Thm_GlobalTheory_WeightZeroValue_keeps_only_lower
-- name    : GlobalTheory.WeightZeroValue.keeps_only_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:09.527033+00:00
-- url     : https://prove2.me/theorems/90c71142-9af2-5491-8cd4-ad9ded35d7de
-- title:
--   Weight Zero Value: keeps only lower
-- statement:
--   The Weight Zero Value construction uses the keeps only lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/WeightZeroSectionValueConjPoint.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/WeightZeroSectionValueConjPoint.lean#L94-L103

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

theorem GlobalTheory.WeightZeroValue.keeps_only_lower {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0) {τ : E →+* ℂ}
    {M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ} (h0 : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i ≠ 0) :
    Keeps σ f (only τ M) := by sorry
