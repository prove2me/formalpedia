-- Prove2me | Theorems.hex_c5.hex_fb.Thm_GlobalTheory_FockDegreeGap_letters_place
-- name    : GlobalTheory.FockDegreeGap.letters_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:23:58.167399+00:00
-- url     : https://prove2.me/theorems/c5fb5639-18ec-5d75-8c09-4ad2fd66eb84
-- title:
--   Fock Degree Gap: letters place
-- statement:
--   The Fock Degree Gap construction uses the letters place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeGapBound.lean#L165-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeGapBound.lean#L165-L243

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.FockDegreeGap.letters_place (L : SizeData₂ D) (hK : KapDef D) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau)
    (hw : 0 ≤ wj D (i + 1) τ) :
    |((((∑ a, |D.what₂.kaBig (i + 1) τ a|) + ∑ a, |D.what₂.kaSmall (i + 1) τ a| : ℤ)) : ℝ) -
        ((D.R.k : ℝ) - 1) * wj D (i + 1) τ| ≤
      D.R.k * (L.Sc + 2 * D.R.N D.R.m) + 2 * D.R.m * (L.etaSz + 2 * D.R.N D.R.m) := by sorry
