-- Prove2me | Theorems.hex_d6.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Plug_MeanTop_spread_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.MeanTop.spread_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:25.299541+00:00
-- url     : https://prove2.me/theorems/d6dbe1e5-7c55-564a-9e1c-388c32efd235
-- title:
--   Mean Top: spread nonneg
-- statement:
--   The Mean Top construction uses the spread nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianCmCompLawsBound.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianCmCompLawsBound.lean#L32-L38

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_75.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CostTwoLogBoundStatement
import Definitions.hex_95.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBoundStatement
import Definitions.hex_37.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGoodLevelStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_c6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianCmCompLawsBound
import Theorems.hex_00.hex_00.Thm_GlobalTheory_PushInv_spread
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_TorsionGen_spread
import Theorems.hex_ae.hex_81.Thm_PI_FdFjNearSup_W_spread_nonneg
import Theorems.hex_c7.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_spread_nonneg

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.MeanTop

theorem GlobalTheory.CompanionTheory.Ar.Plug.MeanTop.spread_nonneg {Ψ : Type} [Fintype Ψ] {N : ℕ} (hN : 0 < N) (u : Top.Wt Ψ N) : 0 ≤ Top.spread u := by sorry
