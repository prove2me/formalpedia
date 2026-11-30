-- Prove2me | Theorems.hex_6b.hex_5b.Thm_Formalism_LFunctionChainParameters_DeficitSplitLemmas_geom_odd
-- name    : Formalism.LFunctionChainParameters.DeficitSplitLemmas.geom_odd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:13:06.154436+00:00
-- url     : https://prove2.me/theorems/6b5bbee6-7d56-44f5-9d58-adb65ac32ab4
-- title:
--   Deficit Split Lemmas: geom odd
-- statement:
--   The Deficit Split Lemmas construction uses the geom odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/AdmissibleSchurLemma.lean#L254-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/AdmissibleSchurLemma.lean#L254-L276

import Definitions.hex_92.hex_83.Def_Formalism_SizeWindowBrackets_SecondKindBucket
import Definitions.hex_13.hex_c6.Def_Formalism_LogFactorialBounds_LogFactorialProofs_PrimeSum
import Definitions.hex_3e.hex_e8.Def_Formalism_RankGapBounds_RankGapProofs_RankGapDecayHypothesis
import Definitions.hex_76.hex_a8.Def_Formalism_RankGapBounds_RankGapProofs_PmModulusFacts
import Definitions.hex_bb.hex_22.Def_Formalism_RankGapBounds_RankGapProofs_FourNotDvdOddSqAddOne
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.DeficitSplitLemmas
open Finset Classical
noncomputable section

theorem Formalism.LFunctionChainParameters.DeficitSplitLemmas.geom_odd (I : Finset ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hI : ∀ i ∈ I, Odd i) :
    ∑ i ∈ I, q ^ i ≤ 4 / 3 * q := by sorry
