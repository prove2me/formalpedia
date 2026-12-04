-- Prove2me | Theorems.hex_c7.hex_c5.Thm_GlobalTheory_Survey_StandardDeterminantUnits_val_le_one_of_intAt
-- name    : GlobalTheory.Survey.StandardDeterminantUnits.val_le_one_of_intAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:31.10748+00:00
-- url     : https://prove2.me/theorems/c7c53ca1-bcbc-5b46-a5c0-1a094a82fa80
-- title:
--   Standard Determinant Units: val le one of int At
-- statement:
--   The Standard Determinant Units construction uses the val le one of int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/StandardDeterminantUnits.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/StandardDeterminantUnits.lean#L18-L24

import Mathlib
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.StandardDeterminantUnits
open Formalism.L2.Col Formalism.HermitianLatticesTheory GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]

theorem GlobalTheory.Survey.StandardDeterminantUnits.val_le_one_of_intAt {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : IntAt P a) : P.valuation E a ≤ 1 := by sorry
