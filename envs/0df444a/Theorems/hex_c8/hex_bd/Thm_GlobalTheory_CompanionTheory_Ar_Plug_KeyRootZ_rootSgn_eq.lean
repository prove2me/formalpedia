-- Prove2me | Theorems.hex_c8.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Plug_KeyRootZ_rootSgn_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ.rootSgn_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:53:33.033531+00:00
-- url     : https://prove2.me/theorems/c8bdbbac-ce70-5a87-bd9c-3cff2ef5c63d
-- title:
--   Key Root Z: root Sgn eq
-- statement:
--   The Key Root Z construction uses the root Sgn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenericFrameRootOrigin.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenericFrameRootOrigin.lean#L82-L85

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBound
import Definitions.hex_ba.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatio
import Definitions.hex_85.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
import Definitions.hex_fb.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelLatticeStatement
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_26.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLocalChartCentre
import Definitions.hex_09.hex_e2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_SubringSpecMorphismExt
import Definitions.hex_4f.hex_a0.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeLocalRing
import Definitions.hex_a4.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieModelLocalSubringAction
import Definitions.hex_b2.hex_48.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EigenLatticeDecomposition
import Definitions.hex_3d.hex_3f.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeActionStable
import Definitions.hex_7b.hex_e4.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ConstantRegularAwayFibres
import Definitions.hex_38.hex_8b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenericFrameRootOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open AlgebraicGeometry CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ

theorem GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ.rootSgn_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
    (r : RootIx Dw) : HodgeCpt.rootSgn Dw r = 1 ∨ HodgeCpt.rootSgn Dw r = -1 := by sorry
