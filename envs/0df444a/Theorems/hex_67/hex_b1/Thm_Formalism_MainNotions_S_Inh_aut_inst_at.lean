-- Prove2me | Theorems.hex_67.hex_b1.Thm_Formalism_MainNotions_S_Inh_aut_inst_at
-- name    : Formalism.MainNotions.S.Inh.aut_inst_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:06.157696+00:00
-- url     : https://prove2.me/theorems/67b15c1d-4b0a-57a2-82a4-eb8614fc911e
-- title:
--   Inh: aut inst at
-- statement:
--   The Inh construction uses the aut inst at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L796-L799
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L796-L799

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.MainNotions.S.Inh.aut_inst_at (D : D7) :
    ∃ (I : AutInst) (hn : I.n = D.R.r), I.f = D.R.f ∧ I.rd = D.host.rdE ∧
      ∀ v (i : Fin I.n), I.ε v i = epsS D.R (Fin.cast hn i) := by sorry
