-- Prove2me | Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.b_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:34:02.836571+00:00
-- url     : https://prove2.me/theorems/d3de172a-a3ab-55a5-9084-b6e2ae7f49fc
-- title:
--   Num: b pos
-- statement:
--   The Num construction uses the b pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/DiscriminantPowEightLeSqrt.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/DiscriminantPowEightLeSqrt.lean#L61-L63

import Definitions.hex_e5.hex_12.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LargeConstantLeParamCube
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_e1.hex_ce.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_DiscriminantPowEightLeSqrt
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos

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
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.b_pos (L : SizeData₂ D) : 0 < L.sc.b := by sorry
