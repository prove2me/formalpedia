-- Prove2me | Theorems.hex_7c.hex_08.Thm_GlobalTheory_CovTop_WtShape_len_le
-- name    : GlobalTheory.CovTop.WtShape.len_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:12:48.960015+00:00
-- url     : https://prove2.me/theorems/7c0821fa-efca-5654-a549-5a7d4f09e9b2
-- title:
--   Wt Shape: len le
-- statement:
--   The Wt Shape construction uses the len le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L470-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L470-L514

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Theorems.hex_c2.hex_76.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_len_le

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

theorem GlobalTheory.CovTop.WtShape.len_le (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) :
    T.PP ^ 2 * (T.Dp : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ) ≤ (T.TO : ℝ) := by sorry
