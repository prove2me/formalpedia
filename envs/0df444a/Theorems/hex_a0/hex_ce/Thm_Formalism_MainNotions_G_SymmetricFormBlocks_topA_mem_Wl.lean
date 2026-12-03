-- Prove2me | Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_topA_mem_Wl
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.topA_mem_Wl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:20.950564+00:00
-- url     : https://prove2.me/theorems/a0ce55f4-c563-5bb6-a25f-8caefd5a1308
-- title:
--   Symmetric Form Blocks: top A mem Wl
-- statement:
--   The Symmetric Form Blocks construction uses the top A mem Wl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L30-L34

import Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
import Definitions.hex_84.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMSizeOf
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
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.topA_mem_Wl {dl : DCl X} {a : Fin X.s → ℕ} (ha : a ∈ cbox C0 CE1 CE2 X dl) (l : Fin X.s) :
    topA C0 CE1 CE2 X dl l ∈ Wl C0 CE1 CE2 X dl l := by sorry
