-- Prove2me | Theorems.hex_81.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_sgTop_inj
-- name    : Formalism.MainNotions.flipOneThree.Pf.sgTop_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:28.086269+00:00
-- url     : https://prove2.me/theorems/813b6cc0-ed4a-5d6e-9654-51bc1f77e02c
-- title:
--   Pf: sg Top inj
-- statement:
--   The Pf construction uses the sg Top inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L61-L74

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

theorem Formalism.MainNotions.flipOneThree.Pf.sgTop_inj (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Function.Injective (sgTop TT j) := by sorry
