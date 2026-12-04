-- Prove2me | Theorems.hex_c8.hex_4e.Thm_Formalism_MainNotions_S_Inh_aut_local_bundle
-- name    : Formalism.MainNotions.S.Inh.aut_local_bundle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:07.458172+00:00
-- url     : https://prove2.me/theorems/c84e127c-52a3-590c-8e02-e8cb8bba9dbd
-- title:
--   Inh: aut local bundle
-- statement:
--   The Inh construction uses the aut local bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L375-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L375-L398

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

theorem Formalism.MainNotions.S.Inh.aut_local_bundle (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    Formalism.QuantumDeterminants.IsHCParam (Formalism.REAL.rhoC (allPos n)) ∧
    IsDS (allPos n) (Formalism.REAL.rhoC (allPos n)) (aut_triv n) ∧
    IsOrthProjOnto (ContinuousLinearMap.id ℂ ℂ) (lowKSub (allPos n) (Formalism.REAL.rhoC (allPos n)) (aut_triv n)) ∧
    IsHighestUnit (allPos n) (Formalism.REAL.rhoC (allPos n)) (aut_triv n) (1 : ℂ) ∧
    IsLowUnit (allPos n) (Formalism.REAL.rhoC (allPos n)) (aut_triv n) (1 : ℂ) ∧
    Formalism.QuantumDeterminants.GapAtLeast (allPos n) (Formalism.REAL.rhoC (allPos n)) h ∧
    120 * (n : ℝ) * ((min (Formalism.MainNotions.PlaceDegreeData.pOf (allPos n)) (Formalism.MainNotions.PlaceDegreeData.qOf (allPos n)) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by sorry
