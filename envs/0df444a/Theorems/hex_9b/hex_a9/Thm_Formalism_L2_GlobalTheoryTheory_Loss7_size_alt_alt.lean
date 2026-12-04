-- Prove2me | Theorems.hex_9b.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_size_alt_alt
-- name    : Formalism.L2.GlobalTheoryTheory.Loss7.size_alt_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:48.214199+00:00
-- url     : https://prove2.me/theorems/9ba9876d-b07a-569e-8681-6e5ae4dc7324
-- title:
--   Loss7: size alt alt
-- statement:
--   The Loss7 construction uses the size alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L173-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L173-L226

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
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.GlobalTheoryTheory.Loss7.size_alt_alt (sN : SizeN L) (sM : SizeM L) (sTT : SizeTT L) (h24 : 24 ≤ L.sc.x ^ ((1 : ℝ) / 4)) :
    (2 / L.sc.x ^ (-L.sc.eps) + 4) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) *
      (2 * L.sc.x ^ (L.sc.eps / 3)) ≤ L.sc.x ^ (-9 : ℝ) := by sorry
