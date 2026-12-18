-- Prove2me | Theorems.hex_be.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SlopeVol_modelSmall_encard_le
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol.modelSmall_encard_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:16:09.727474+00:00
-- url     : https://prove2.me/theorems/be7c858e-c445-5e44-b812-31b0435a2838
-- title:
--   Slope Vol: model Small encard le
-- statement:
--   The Slope Vol construction uses the model Small encard le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformAllNormHeightBound.lean#L248-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformAllNormHeightBound.lean#L248-L292

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormDegreeBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_0e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionWeightBoundStatement
import Definitions.hex_52.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormAllTowerBoundStatement
import Definitions.hex_b9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LowHeightOfGivenStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CountVolumePowerComparisonStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_31.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol.modelSmall_encard_le [IsGalois ℚ E] (hGv : Top.Given) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
    (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c) (hL : CompLaws U h e) (hUn : Ref.UnifAll Xo c) {x : ℝ}
    (hx : ∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x)
    (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (Dw.p + Dw.q))
    (o : Top.GoodOrigin Y T) (Bn : ℕ) (b : T.Comp) (Fr : Small.GenFrame (o.toTowerOrigin.Or Bn b)) (Z : Comp Xo c)
    (Rd : Reading Fr h Z) (hGeo : GeoRead Rd) (u : GlobalTheory.AllWt.Weight Dw) (hanti : ∀ τ, StrictAnti (u τ)) (hHT : HTLow Xo c) {Bd : ℝ}
    (hS : GlobalTheory.CompHt.htPrimes l Bd = ↑(o.toTowerOrigin.S Bn)) (hd : 0 < (o.toTowerOrigin.Or Bn b).Fl.deg)
    (k₀ : ℕ) (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (f : Fin (o.toTowerOrigin.Or Bn b).Fl.deg → (T.M Bn b).Ω)
    (hfs : ∀ i, f i ∈ modelSmall (o.toTowerOrigin.Or Bn b) (k₀ • u) R₀)
    (hinj : ∀ (v : GlobalTheory.AllWt.Weight Dw) (s : (T.M Bn b).Ω), (∀ i, trOf Rd v (s * f i) = 0) → s = 0)
    (τ : ℕ) (hτ : 0 < τ) {R R' : ℝ} (hR : 0 ≤ R)
    (hnum : (clearN E (o.toTowerOrigin.S Bn) ((τ + k₀) • u) : ℝ) *
      (((o.toTowerOrigin.Or Bn b).Fl.deg : ℝ) * (R * R₀)) ≤ R') :
    (modelSmall (o.toTowerOrigin.Or Bn b) (τ • u) R).encard ≤
      (GlobalTheory.CompHt.smallOn U x (GlobalTheory.CompHt.mixVals Xo c Bd) Z ((τ + k₀) • GlobalTheory.AllWt.wtOf Dw u 0) R').encard ^
        (o.toTowerOrigin.Or Bn b).Fl.deg := by sorry
