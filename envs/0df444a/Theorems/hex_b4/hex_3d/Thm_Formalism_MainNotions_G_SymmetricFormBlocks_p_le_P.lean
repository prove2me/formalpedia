-- Prove2me | Theorems.hex_b4.hex_3d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_p_le_P
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.p_le_P
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:14:25.234934+00:00
-- url     : https://prove2.me/theorems/b43def11-e400-5c4e-8702-8f5104a4b733
-- title:
--   Symmetric Form Blocks: p le P
-- statement:
--   The Symmetric Form Blocks construction uses the p le P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegDistsLtG.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegDistsLtG.lean#L51-L59

import Definitions.hex_ab.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMExists
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
import Definitions.hex_04.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegDistsLtG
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.p_le_P (u : Fin X.s) : X.p ≤ (X.S C0 CE1 CE2).P X.p u := by sorry
