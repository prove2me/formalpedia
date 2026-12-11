-- Prove2me | Theorems.hex_87.hex_36.Thm_GlobalTheory_CovTop_WtShape_gap_le
-- name    : GlobalTheory.CovTop.WtShape.gap_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:25:56.166357+00:00
-- url     : https://prove2.me/theorems/87364eba-2856-5c91-92b5-a345682812b9
-- title:
--   Wt Shape: gap le
-- statement:
--   The Wt Shape construction uses the gap le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L516-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L516-L543

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_GLm_Cell_Ov_tt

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

theorem GlobalTheory.CovTop.WtShape.gap_le (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) (tt : ℝ) (hT0 : 0 ≤ tt) (hTO : tt ≤ (T.TO : ℝ)) :
    (tt + T.Dp + 2) * (tt + T.Dp + 2 + 2 * (D.R.r : ℝ)) + 1 ≤ 4 * ((D.s.Del : ℚ) : ℝ) ∧
      (tt + T.Dp + 2) * (tt + T.Dp + 2 + 2 * (D.R.r : ℝ)) + 1 ≤ LevelStarExponents.h0 L := by sorry
