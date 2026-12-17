-- Prove2me | Theorems.hex_c4.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Plug_IndependentCountBound_card_le_of_intIndep
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.card_le_of_intIndep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:36.772804+00:00
-- url     : https://prove2.me/theorems/c46f1245-5303-5cdc-9a3e-c71107036d52
-- title:
--   Independent Count Bound: card le of int Indep
-- statement:
--   The Independent Count Bound construction uses the card le of int Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L28-L60

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionHeightBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_e4.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsTowerBoundStatement
import Definitions.hex_b5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormTowerBoundStatement
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightZeroSectionMembershipStatement
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightCount
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.card_le_of_intIndep {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V] {d n : ℕ}
    (g : Fin n → Fin d → V) (hg : LinearIndependent ℤ g) :
    (n : ℕ∞) ≤ ((Module.finrank ℚ F * d : ℕ) : ℕ∞) * Cardinal.toENat (Module.rank F V) := by sorry
