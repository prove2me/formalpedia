-- Prove2me | Theorems.hex_85.hex_1b.Thm_Formalism_MainNotions_flipOneThree_Pf_instance_window_eq
-- name    : Formalism.MainNotions.flipOneThree.Pf.instance_window_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:42.794017+00:00
-- url     : https://prove2.me/theorems/851b8f15-ddb9-5209-b512-fba535e1d39c
-- title:
--   Pf: instance window eq
-- statement:
--   The Pf construction uses the instance window eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L127-L136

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

theorem Formalism.MainNotions.flipOneThree.Pf.instance_window_eq (K : Cst) (X : Dat) (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) :
    (instOf K X R jj B).winA = X.WaP K := by sorry
