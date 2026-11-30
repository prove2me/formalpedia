-- Prove2me | Theorems.hex_90.hex_af.Thm_PositivityTheory_KB_sBStarOdd_of
-- name    : PositivityTheory.KB.sBStarOdd_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:15.943924+00:00
-- url     : https://prove2.me/theorems/90af6ab6-6eb6-40a7-9353-a5452fe464e7
-- title:
--   KB: s BStar Odd of
-- statement:
--   The KB construction uses the s BStar Odd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddSpanRank/SBStarOddOf.lean#L13-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddSpanRank/SBStarOddOf.lean#L13-L78

import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
import Definitions.hex_e2.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddSpanRank_RankSpanLe
import Definitions.hex_90.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddSpanRank_SBStarOddOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open PrimeModuloFree LargePrimeDiscriminant

theorem PositivityTheory.KB.sBStarOdd_of : SBStarOdd := by sorry
