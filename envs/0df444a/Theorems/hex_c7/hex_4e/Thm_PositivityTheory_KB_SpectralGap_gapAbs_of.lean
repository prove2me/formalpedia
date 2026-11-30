-- Prove2me | Theorems.hex_c7.hex_4e.Thm_PositivityTheory_KB_SpectralGap_gapAbs_of
-- name    : PositivityTheory.KB.SpectralGap.gapAbs_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:26.846577+00:00
-- url     : https://prove2.me/theorems/c74e1c97-aac6-5365-a8de-8d60efab2aa2
-- title:
--   Spectral Gap: gap Abs of
-- statement:
--   The Spectral Gap construction uses the gap Abs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGapAbs.lean#L12-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGapAbs.lean#L12-L197

import Definitions.hex_84.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAng
import Definitions.hex_d9.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PGap

theorem PositivityTheory.KB.SpectralGap.gapAbs_of : Hilb → Design → Unfold → AEConst → GapAbs := by sorry
