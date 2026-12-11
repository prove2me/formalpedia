-- Prove2me | Theorems.hex_b3.hex_7f.Thm_SingularityLab_Geometry_LorentzMetricC2_variation_of_flow
-- name    : SingularityLab.Geometry.LorentzMetricC2.variation_of_flow
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:30:01.429296+00:00
-- url     : https://prove2.me/theorems/b37fc463-470e-523e-9d67-87d7f3a45ed6
-- title:
--   variation of flow
-- statement:
--   **First variation of the actual phase flow along a curve of data**: actual parameter
--   derivatives, their linearized spray equation, `D_tW = Z + Γ(v,W)`, the Jacobi equation and the
--   initial data `(j, w + Γ(x₀)(v₀,j))`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
--     {M : SingularityLab.Geometry.LorentzMetricC2 E} {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × E × E → E × E},
--     M.IsC1PhaseFlow t₀ ε V Φ →
--       (∀ z ∈ V,
--           ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasFDerivAt (fun q => Φ (t, q)) (SingularityLab.Geometry.initDeriv Φ t z) z) →
--         (∀ z ∈ V, SingularityLab.Geometry.initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) →
--           (∀ z ∈ V,
--               ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                 ∀ (h : E × E),
--                   HasDerivAt (fun τ => (SingularityLab.Geometry.initDeriv Φ τ z) h)
--                     ((fderiv ℝ M.geodesicField (Φ (t, z))) ((SingularityLab.Geometry.initDeriv Φ t z) h)) t) →
--             ∀ {zc : ℝ → E × E} {δ : ℝ},
--               0 < δ →
--                 (∀ s ∈ Set.Ioo (-δ) δ, zc s ∈ V) →
--                   ContDiffOn ℝ 1 zc (Set.Ioo (-δ) δ) →
--                     (∀ s ∈ Set.Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Set.Ioo (t₀ - ε) (t₀ + ε))) ∧
--                       ContDiffOn ℝ 1 (fun q => Φ (q.2, zc q.1)) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
--                         (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                             (SingularityLab.Geometry.varPos Φ zc t, SingularityLab.Geometry.varVel Φ zc t) =
--                                 (SingularityLab.Geometry.initDeriv Φ t (zc 0)) (deriv zc 0) ∧
--                               HasDerivAt (SingularityLab.Geometry.varPos Φ zc) (SingularityLab.Geometry.varVel Φ zc t) t ∧
--                                 HasDerivAt (SingularityLab.Geometry.varVel Φ zc)
--                                     (-(((fderiv ℝ M.Γ (Φ (t, zc 0)).1) (SingularityLab.Geometry.varPos Φ zc t))
--                                               (Φ (t, zc 0)).2)
--                                             (Φ (t, zc 0)).2 -
--                                         ((M.Γ (Φ (t, zc 0)).1) (SingularityLab.Geometry.varVel Φ zc t)) (Φ (t, zc 0)).2 -
--                                       ((M.Γ (Φ (t, zc 0)).1) (Φ (t, zc 0)).2) (SingularityLab.Geometry.varVel Φ zc t))
--                                     t ∧
--                                   M.covD (fun τ => (Φ (τ, zc 0)).1) (SingularityLab.Geometry.varPos Φ zc) t =
--                                     SingularityLab.Geometry.varVel Φ zc t +
--                                       ((M.Γ (Φ (t, zc 0)).1) (Φ (t, zc 0)).2) (SingularityLab.Geometry.varPos Φ zc t)) ∧
--                           M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (SingularityLab.Geometry.varPos Φ zc)
--                               (Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
--                             SingularityLab.Geometry.varPos Φ zc t₀ = (deriv zc 0).1 ∧
--                               M.covD (fun τ => (Φ (τ, zc 0)).1) (SingularityLab.Geometry.varPos Φ zc) t₀ =
--                                 (deriv zc 0).2 + ((M.Γ (zc 0).1) (zc 0).2) (deriv zc 0).1
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2PhaseFlow.lean, SingularityLab.Geometry.LorentzMetricC2.variation_of_flow, lines 122–232. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2PhaseFlow.lean#L122-L232. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzMetricC2
variable (M : LorentzMetricC2 E)
variable {M}

theorem SingularityLab.Geometry.LorentzMetricC2.variation_of_flow {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}
    (hΦ : M.IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
    (∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Ioo (t₀ - ε) (t₀ + ε))) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Φ (q.2, zc q.1)) (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
    (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      (varPos Φ zc t, varVel Φ zc t) = initDeriv Φ t (zc 0) (deriv zc 0) ∧
      HasDerivAt (varPos Φ zc) (varVel Φ zc t) t ∧
      HasDerivAt (varVel Φ zc)
        (-(fderiv ℝ M.Γ (Φ (t, zc 0)).1 (varPos Φ zc t) (Φ (t, zc 0)).2 (Φ (t, zc 0)).2) -
          M.Γ (Φ (t, zc 0)).1 (varVel Φ zc t) (Φ (t, zc 0)).2 -
          M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varVel Φ zc t)) t ∧
      M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t =
        varVel Φ zc t + M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
    M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) (Ioo (t₀ - ε) (t₀ + ε)) ∧
    varPos Φ zc t₀ = (deriv zc 0).1 ∧
    M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t₀ =
      (deriv zc 0).2 + M.Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by sorry
