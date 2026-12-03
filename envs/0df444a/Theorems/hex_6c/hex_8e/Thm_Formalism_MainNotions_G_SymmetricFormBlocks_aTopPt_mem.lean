-- Prove2me | Theorems.hex_6c.hex_8e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_aTopPt_mem
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.aTopPt_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:30.233151+00:00
-- url     : https://prove2.me/theorems/6c8edf52-ec1e-5caf-9d10-c29aceb0f27f
-- title:
--   Symmetric Form Blocks: a Top Pt mem
-- statement:
--   The Symmetric Form Blocks construction uses the a Top Pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L36-L41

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.aTopPt_mem {dl : DCl X} {a : Fin X.s → ℕ} (ha : a ∈ cbox C0 CE1 CE2 X dl) :
    aTopPt C0 CE1 CE2 X dl a ∈ cbox C0 CE1 CE2 X dl := by sorry
