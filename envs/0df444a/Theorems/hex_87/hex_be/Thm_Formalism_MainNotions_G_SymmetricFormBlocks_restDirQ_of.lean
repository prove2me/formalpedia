-- Prove2me | Theorems.hex_87.hex_be.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDirQ_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restDirQ_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:52.617823+00:00
-- url     : https://prove2.me/theorems/87beb7b3-5f52-433e-8c83-f1e355e93f03
-- title:
--   Symmetric Form Blocks: rest Dir Q of
-- statement:
--   The Symmetric Form Blocks construction uses the rest Dir Q of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestSumSpan.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestSumSpan.lean#L29-L31

import Definitions.hex_38.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOf
import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan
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
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restDirQ_of (h1 : RestLvlDim C0 CE1 CE2 X) (h2 : RestSumSpan C0 CE1 CE2 X) : RestDirQ C0 CE1 CE2 X := by sorry
