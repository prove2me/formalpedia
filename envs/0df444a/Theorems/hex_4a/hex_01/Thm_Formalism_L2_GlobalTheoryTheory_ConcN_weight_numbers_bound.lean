-- Prove2me | Theorems.hex_4a.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_weight_numbers_bound
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.weight_numbers_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:03.546965+00:00
-- url     : https://prove2.me/theorems/4a012491-548e-5b39-bef5-1d671acd2d6a
-- title:
--   Conc N: weight numbers bound
-- statement:
--   The Conc N construction uses the weight numbers bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L130-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L130-L302

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.ConcN.weight_numbers_bound : WeightNumbersBound := by sorry
