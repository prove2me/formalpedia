-- Prove2me | Theorems.hex_a2.hex_f6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_segDists_lt_G
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.segDists_lt_G
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:14:38.476005+00:00
-- url     : https://prove2.me/theorems/a2f6f224-eba3-547c-839e-90acf2e4076d
-- title:
--   Symmetric Form Blocks: seg Dists lt G
-- statement:
--   The Symmetric Form Blocks construction uses the seg Dists lt G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegDistsLtG.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegDistsLtG.lean#L27-L36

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.segDists_lt_G {n' : ℕ} (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (u : Fin (segS TT j)) :
    (segDists TT j).get u < segG TT j := by sorry
