-- Prove2me | Theorems.hex_c8.hex_b1.Thm_GlobalTheory_JetFrameCompare_isSpelling_stdWord
-- name    : GlobalTheory.JetFrameCompare.isSpelling_stdWord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:02.058126+00:00
-- url     : https://prove2.me/theorems/c8b16416-1295-5c2d-9ce6-0c33b1b7a502
-- title:
--   Jet Frame Compare: is Spelling std Word
-- statement:
--   The Jet Frame Compare construction uses the is Spelling std Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfUnitCoord.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfUnitCoord.lean#L56-L59

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TaylorCoefficientForms
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorCoordinateForms
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.JetFrameCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.DimensionVariation
variable {E κ W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.JetFrameCompare.isSpelling_stdWord [Fintype κ] [DecidableEq κ] : TensorCoordinateForms.IsSpelling (stdWord (κ := κ)) := by sorry
