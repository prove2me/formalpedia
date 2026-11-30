-- Prove2me | Theorems.hex_79.hex_b0.Thm_Formalism_MainNotions_flipOneThree_Pf_local_hypothesis_of_global
-- name    : Formalism.MainNotions.flipOneThree.Pf.local_hypothesis_of_global
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:01:48.484928+00:00
-- url     : https://prove2.me/theorems/79b0b15f-a9c9-5019-af76-68fb298a0df4
-- title:
--   Pf: local hypothesis of global
-- statement:
--   The Pf construction uses the local hypothesis of global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L112-L119

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.local_hypothesis_of_global (K : Cst) (X : Dat) (aT bT : Fin X.n' → ℕ)
    (h : HypI K.C₀ K.CH X.p X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) (X.a : ℝ) X.b' X.bl X.bu X.ccl X.Dp X.cStar) :
    Formalism.MainNotions.ColumnSystems.WindowHypotheses K.C₀ K.CH K.CH K.CH K.CH K.CH (locOf X aT bT) := by sorry
