-- Prove2me | Theorems.hex_6b.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_exists_le_of_sum
-- name    : Formalism.L2.GlobalTheoryTheory.Loss7.exists_le_of_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:49.434552+00:00
-- url     : https://prove2.me/theorems/6bad0de1-f850-5b28-9394-d7d770816622
-- title:
--   Loss7: exists le of sum
-- statement:
--   The Loss7 construction uses the exists le of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L230-L236

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss

theorem Formalism.L2.GlobalTheoryTheory.Loss7.exists_le_of_sum {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (B : ℝ)
    (h : ∑ o, F o ≤ (Fintype.card Ω : ℝ) * B) : ∃ o, F o ≤ B := by sorry
