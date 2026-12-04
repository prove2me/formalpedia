-- Prove2me | Theorems.hex_70.hex_d1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_isL
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.isL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:01.203134+00:00
-- url     : https://prove2.me/theorems/70d1df94-d6f0-5c03-b9e9-f153f6721cfe
-- title:
--   Run N: is L
-- statement:
--   The Run N construction uses the is L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L204-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L204-L232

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
variable {D : D7}
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
variable (X : RunN D)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.isL : IsL D X.ka X.wL X.T X.nW := by sorry
