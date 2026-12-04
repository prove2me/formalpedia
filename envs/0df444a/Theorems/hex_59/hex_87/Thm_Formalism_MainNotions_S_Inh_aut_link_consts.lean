-- Prove2me | Theorems.hex_59.hex_87.Thm_Formalism_MainNotions_S_Inh_aut_link_consts
-- name    : Formalism.MainNotions.S.Inh.aut_link_consts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:54.34917+00:00
-- url     : https://prove2.me/theorems/59878aa6-009c-535e-b496-420a58279ab8
-- title:
--   Inh: aut link consts
-- statement:
--   The Inh construction uses the aut link consts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L803-L811
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L803-L811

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

theorem Formalism.MainNotions.S.Inh.aut_link_consts : ∃ (ca : List ℝ → Formalism.MainNotions.AdmissibleBoundsFromSource.AdmC) (C A : List ℝ → ℝ),
    (∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps), (ca Fm.cOut).Ok (Fm.CYL + 1)) ∧
    (∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps), 0 ≤ C Fm.cOut ∧ 2 * (Fm.CYL + 1) ≤ A Fm.cOut) := by sorry
