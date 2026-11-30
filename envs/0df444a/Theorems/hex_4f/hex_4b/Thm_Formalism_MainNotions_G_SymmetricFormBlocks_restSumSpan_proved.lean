-- Prove2me | Theorems.hex_4f.hex_4b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSumSpan_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restSumSpan_proved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:47.941605+00:00
-- url     : https://prove2.me/theorems/4f4bc12b-801c-5123-94d7-97ecd9faab6e
-- title:
--   Symmetric Form Blocks: rest Sum Span proved
-- statement:
--   The Symmetric Form Blocks construction uses the rest Sum Span proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SumFinrankLeOfIndep.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SumFinrankLeOfIndep.lean#L99-L108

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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restSumSpan_proved : RestSumSpan C0 CE1 CE2 X := by sorry
