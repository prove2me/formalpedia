-- Prove2me | Theorems.hex_b1.hex_90.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_seg_unique
-- name    : Formalism.MainNotions.flipOneThree.Pf.sg_seg_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:40.143474+00:00
-- url     : https://prove2.me/theorems/b190e1da-56ed-52fa-8ba6-c94e8c2c075f
-- title:
--   Pf: sg seg unique
-- statement:
--   The Pf construction uses the sg seg unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L80-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L80-L102

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.sg_seg_unique (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (j j' : Fin (numSeg TT)) (i : Fin (segS TT j))
    (i' : Fin (segS TT j')) (h : segPos TT j i = segPos TT j' i') : j = j' := by sorry
