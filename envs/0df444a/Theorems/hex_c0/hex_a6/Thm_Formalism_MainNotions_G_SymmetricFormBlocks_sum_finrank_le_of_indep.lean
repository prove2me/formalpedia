-- Prove2me | Theorems.hex_c0.hex_a6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sum_finrank_le_of_indep
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.sum_finrank_le_of_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:00.251609+00:00
-- url     : https://prove2.me/theorems/c0a6640e-8eb3-5dff-987f-38fccc543cec
-- title:
--   Symmetric Form Blocks: sum finrank le of indep
-- statement:
--   The Symmetric Form Blocks construction uses the sum finrank le of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SumFinrankLeOfIndep.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SumFinrankLeOfIndep.lean#L12-L40

import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.sum_finrank_le_of_indep {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    (f : ι → Submodule K V) (hf : iSupIndep f) (T : Submodule K V) [FiniteDimensional K T] (s : Finset ι)
    (hle : ∀ i ∈ s, f i ≤ T) : ∑ i ∈ s, Module.finrank K (f i) ≤ Module.finrank K T := by sorry
