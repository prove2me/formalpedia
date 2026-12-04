-- Prove2me | Theorems.hex_da.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_nonneg
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:43:09.751198+00:00
-- url     : https://prove2.me/theorems/da8a2cac-1258-527b-bbc2-25c5432d0f62
-- title:
--   Num: s A nonneg
-- statement:
--   The Num construction uses the s A nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L37-L37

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_nonneg (p l g : ℕ) : 0 ≤ sA p l g := by sorry
