-- Prove2me | Theorems.hex_b4.hex_82.Thm_Formalism_LFunctionChainParameters_DeficitSplitLemmas_geom_pos
-- name    : Formalism.LFunctionChainParameters.DeficitSplitLemmas.geom_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:16:34.858802+00:00
-- url     : https://prove2.me/theorems/b482dbb9-7045-4529-a626-e14358d92c80
-- title:
--   Deficit Split Lemmas: geom pos
-- statement:
--   The Deficit Split Lemmas construction uses the geom pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/AdmissibleSchurLemma.lean#L278-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/AdmissibleSchurLemma.lean#L278-L288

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

theorem Formalism.LFunctionChainParameters.DeficitSplitLemmas.geom_pos (I : Finset ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (hI : ∀ i ∈ I, 1 ≤ i) :
    ∑ i ∈ I, q ^ i ≤ q / (1 - q) := by sorry
