-- Prove2me | Theorems.hex_8e.hex_3e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_ge
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:57.279704+00:00
-- url     : https://prove2.me/theorems/8e3e0a48-9b25-56ed-8986-f51b0c56fe3a
-- title:
--   Num: s A ge
-- statement:
--   The Num construction uses the s A ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L28-L35

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_ge (p l g : ℕ) : (p : ℝ) * l ≤ sA p l g := by sorry
