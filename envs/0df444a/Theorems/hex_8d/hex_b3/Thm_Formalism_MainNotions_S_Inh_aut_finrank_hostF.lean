-- Prove2me | Theorems.hex_8d.hex_b3.Thm_Formalism_MainNotions_S_Inh_aut_finrank_hostF
-- name    : Formalism.MainNotions.S.Inh.aut_finrank_hostF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:00:06.736372+00:00
-- url     : https://prove2.me/theorems/8db37710-ad6b-53a1-8216-23aa6274bb97
-- title:
--   Inh: aut finrank host F
-- statement:
--   The Inh construction uses the aut finrank host F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L770-L772
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L770-L772

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] unitary_points_rank_zero_subsingleton
attribute [local instance] aut_compact_allPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.Inh.aut_finrank_hostF (D : D7) : Module.finrank ℚ D.host.F = D.R.f := by sorry
