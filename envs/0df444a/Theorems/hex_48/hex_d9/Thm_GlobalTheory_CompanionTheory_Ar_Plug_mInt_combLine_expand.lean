-- Prove2me | Theorems.hex_48.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Plug_mInt_combLine_expand
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.mInt_combLine_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:40.60228+00:00
-- url     : https://prove2.me/theorems/48d91f15-0a98-5a5a-930b-0c4d55d73311
-- title:
--   Plug: m Int comb Line expand
-- statement:
--   The Plug construction uses the m Int comb Line expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightEstimate.lean#L160-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightEstimate.lean#L160-L177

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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Plug.mInt_combLine_expand {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) {σ : Type} [Fintype σ]
    (L : σ → HermLine ι) (hL : ∀ a, IsSmoothHerm (L a)) (n : Fin e → σ → ℤ) :
    mInt R.A (fun j => potOf R (PB.combLine L (n j))) (fun _ => 1) =
      ∑ w : Fin e → σ, (∏ i, (n i (w i) : ℝ)) * mInt R.A (fun j => potOf R (L (w j))) (fun _ => 1) := by sorry
