-- Prove2me | Theorems.hex_c7.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Plug_FinTr_Approx_exists_loc
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.exists_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:21.169551+00:00
-- url     : https://prove2.me/theorems/c7ec018b-22dd-5f2e-a5f3-4383194a13ca
-- title:
--   Approx: exists loc
-- statement:
--   The Approx construction uses the exists loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L28-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L28-L70

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicApproximationCompleteDvrStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralFrameSubalgebraRelayStatement
import Definitions.hex_fe.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChartNonzeroDenominatorStatement
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightSectionComponentValue
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_AmpleLocal_Sc_exists_loc
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_AmpleLocal_exists_loc
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_e8.hex_56.Thm_GlobalTheory_FramePeriod_exists_loc
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_SectionRingIso_exists_loc
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinTr GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx

theorem GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.exists_loc {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L] (i : R →+* K)
    (hi : Function.Injective i) (g : R) (hg : g ≠ 0) (χ : R →+* L) (hχ : χ g ≠ 0) :
    ∃ (A : Subring K) (ev : A →+* L) (hA : ∀ r, i r ∈ A), (i g)⁻¹ ∈ A ∧ (∀ r, ev ⟨i r, hA r⟩ = χ r) ∧
      ∀ x : A, ∃ (a : R) (k : ℕ), ev x * χ g ^ k = χ a := by sorry
