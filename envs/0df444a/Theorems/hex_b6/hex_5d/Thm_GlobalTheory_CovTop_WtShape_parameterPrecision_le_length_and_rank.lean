-- Prove2me | Theorems.hex_b6.hex_5d.Thm_GlobalTheory_CovTop_WtShape_parameterPrecision_le_length_and_rank
-- name    : GlobalTheory.CovTop.WtShape.parameterPrecision_le_length_and_rank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T22:30:48.59168+00:00
-- url     : https://prove2.me/theorems/b65d5728-25a4-52b9-a490-db846529e782
-- title:
--   Wt Shape: parameter Precision le length and rank
-- statement:
--   The Wt Shape construction uses the parameter Precision le length and rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L282-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L282-L326

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape

theorem GlobalTheory.CovTop.WtShape.parameterPrecision_le_length_and_rank (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P)
    (h1 : 1 ≤ T.PP) (hnW : 1 ≤ T.nWn) :
    T.PP ≤ (T.TO : ℝ) ∧ T.PP ≤ D.R.t := by sorry
