-- Prove2me | Theorems.hex_7d.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Plug_count_le
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.count_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:31.879907+00:00
-- url     : https://prove2.me/theorems/7d699f33-b5e0-5db4-814a-5318e9ce63a5
-- title:
--   Plug: count le
-- statement:
--   The Plug construction uses the count le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightEstimate.lean#L26-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightEstimate.lean#L26-L98

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_bb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneralStatement
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_45.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsCompatibleLawsStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_fe.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithmeticDegreePositiveHermStatement
import Definitions.hex_f8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormSectionCountStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_ee.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightEstimate
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug

theorem GlobalTheory.CompanionTheory.Ar.Plug.count_le {K R Om Ω : Type} [Field K] [NumberField K] [AddCommGroup R] [Module K R] [Field Om] [Algebra K Om]
    [Field Ω] [CharZero Ω] (φ : Om →+* Ω) (V : Submodule K R) (ev : R →ₗ[K] Om)
    (hinj : ∀ v ∈ V, ev v = 0 → v = 0) {d : ℕ} (hd : 0 < d) (f : Fin d → Ω)
    (hf : ∀ a : Fin d → Om, ∑ i, φ (a i) * f i = 0 → a = 0) (w : Ω) (hw : w ≠ 0) (L : AddSubgroup Ω)
    (hL : FiniteDimensional ℚ (Submodule.span ℚ (L : Set Ω)))
    (hmem : ∀ v ∈ V, ∀ i, ∃ N : ℕ, 0 < N ∧ (N : Ω) * (w * φ (ev v) * f i) ∈ L) :
    Cardinal.toENat (Module.rank K V) * ((Module.finrank ℚ K * d : ℕ) : ℕ∞) ≤
      ((Module.finrank ℚ (Submodule.span ℚ (L : Set Ω)) : ℕ) : ℕ∞) := by sorry
