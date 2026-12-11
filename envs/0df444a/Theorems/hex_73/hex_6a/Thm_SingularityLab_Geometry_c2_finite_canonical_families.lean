-- Prove2me | Theorems.hex_73.hex_6a.Thm_SingularityLab_Geometry_c2_finite_canonical_families
-- name    : SingularityLab.Geometry.c2_finite_canonical_families
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:25:56.891469+00:00
-- url     : https://prove2.me/theorems/736a8f67-39e5-573f-8f8a-30857d5504a1
-- title:
--   c2 finite canonical families
-- statement:
--   ONE actual global primitive simultaneously constructs all canonical cell families.
--   The coefficient/profile facts for each cell are derived from SG39 and actual grid positions.
--   All quantitative source/C⁰/C¹/density facts are produced by the proved cell constructors.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
--     {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
--     [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
--     (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
--     (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
--     SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt S σ ell u₀ →
--       ∀ {n : ℝ → E} {screen : Fin k → ℝ → E},
--         S.IsNullFrameAlong (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀) n screen
--             (SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀) →
--           ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
--             SingularityLab.Geometry.C1Along (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀) V₁
--                 (SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀) →
--               SingularityLab.Geometry.C1Along (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀) V₂
--                   (SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀) →
--                 (∀ t ∈ SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀,
--                     S.gA (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀) V₁
--                         (SingularityLab.Geometry.vel (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀)) t =
--                       0) →
--                   (∀ t ∈ SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀,
--                       S.gA (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀) V₂
--                           (SingularityLab.Geometry.vel (SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀)) t =
--                         0) →
--                     0 < τ →
--                       τ < t₁ →
--                         t₁ < b →
--                           b ∈ SingularityLab.Geometry.SG32Spec.normalDom S σ ell u₀ →
--                             V₁ 0 = SingularityLab.Geometry.SG32Spec.surfTan σ u₀ w →
--                               V₁ t₁ = V₂ t₁ →
--                                 V₂ b = 0 →
--                                   (∀ t ∈ Set.Icc 0 τ,
--                                       SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀ t ∈
--                                         (chartAt E (σ u₀)).source) →
--                                     SingularityLab.Geometry.SG34Spec.surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0 →
--                                       ∀ (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ),
--                                         StrictMono u →
--                                           StrictMono v →
--                                             u 0 = τ →
--                                               u (Fin.last N₁) = t₁ →
--                                                 v 0 = t₁ →
--                                                   v (Fin.last N₂) = b →
--                                                     ∀ (e₁ : Fin N₁ → OpenPartialHomeomorph X E)
--                                                       (e₂ : Fin N₂ → OpenPartialHomeomorph X E),
--                                                       (∀ (j : Fin N₁),
--                                                           e₁ j ∈ atlas E X ∧ ∀ t ∈ Set.Icc (u j.castSucc) (u j.succ), ⋯) →
--                                                         (∀ (j : Fin N₂), e₂ j ∈ atlas E X ∧ ∀ (t : ℝ), ⋯) →
--                                                           have γ := SingularityLab.Geometry.SG32Spec.normalGeo S σ ell u₀;
--                                                           have Q := SingularityLab.Geometry.SG39Spec.famSecond S ⋯;
--                                                           have avg := ⋯;
--                                                           ⋯
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2FiniteCanonicalFamilies.lean, SingularityLab.Geometry.c2_finite_canonical_families, lines 37–201. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2FiniteCanonicalFamilies.lean#L37-L201. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_22.hex_db.Def_SingularityLab_C2ProofContext_Geometry_C2ChartCorrectionPhase
import Definitions.hex_9a.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNormalCompatibility
import Definitions.hex_ad.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNullDirections
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_ef.hex_af.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_24.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2DirectionSphereBundle
import Definitions.hex_03.hex_5d.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedCarrierShrink
import Definitions.hex_d7.hex_f1.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedChartRead
import Definitions.hex_93.hex_9e.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedTangent
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_24.hex_b6.Def_SingularityLab_C2ProofContext_Geometry_C2ExpansionFrameInvariant
import Definitions.hex_8e.hex_2f.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleFocalInput
import Definitions.hex_ea.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleNormalData
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_5f.hex_72.Def_SingularityLab_C2ProofContext_Geometry_C2GlobalDirectionScale
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_87.hex_e0.Def_SingularityLab_C2ProofContext_Geometry_C2LocalExpansionRead
import Definitions.hex_7c.hex_c7.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearChartSplice
import Definitions.hex_83.hex_a8.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearJunctionRepair
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_4a.hex_94.Def_SingularityLab_C2ProofContext_Geometry_C2PostFocalAssemblyHelpers
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_a7.hex_4f.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullNormalization
import Definitions.hex_8a.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullRayClassification
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_18.hex_4e.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockGrid
import Definitions.hex_5e.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockRaw
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_1b.hex_3b.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartRepair
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_da.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_94.hex_ad.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.hex_0c.hex_df.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_71.hex_cd.Def_SingularityLab_C2ProofContext_Geometry_SG35Head
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_50.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG39Main
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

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
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.C2AtlasScaleCover
end SingularityLab.Geometry.C2AtlasScaleCover
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart
end SingularityLab.Geometry.C2EmbeddedCarrierChart
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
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
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.SG35Chart
end SingularityLab.Geometry.SG35Chart
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
namespace SingularityLab.Geometry.SG39Spec
end SingularityLab.Geometry.SG39Spec
namespace SingularityLab.Geometry.SG40Spec
end SingularityLab.Geometry.SG40Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
namespace SingularityLab.Geometry.C2AtlasScaleCover.mk
end SingularityLab.Geometry.C2AtlasScaleCover.mk
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
end SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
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
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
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
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
end SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
namespace SingularityLab.Geometry.SG40Spec.GluedData
end SingularityLab.Geometry.SG40Spec.GluedData
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem SingularityLab.Geometry.c2_finite_canonical_families (S : LorentzSpacetimeC2 E X)
    {d k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {n : ℝ → E} {screen : Fin k → ℝ → E}
    (F : S.IsNullFrameAlong (normalGeo S σ ell u₀) n screen (normalDom S σ ell u₀))
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hs₁ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0)
    (hs₂ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₂ (vel (normalGeo S σ ell u₀)) t = 0)
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc₀ : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0)
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁) (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b)
    (e₁ : Fin N₁ → OpenPartialHomeomorph X E) (e₂ : Fin N₂ → OpenPartialHomeomorph X E)
    (hsrc₁ : ∀ j : Fin N₁, e₁ j ∈ atlas E X ∧
      ∀ t ∈ Icc (u j.castSucc) (u j.succ), normalGeo S σ ell u₀ t ∈ (e₁ j).source)
    (hsrc₂ : ∀ j : Fin N₂, e₂ j ∈ atlas E X ∧
      ∀ t ∈ Icc (v j.castSucc) (v j.succ), normalGeo S σ ell u₀ t ∈ (e₂ j).source) :
    let γ := normalGeo S σ ell u₀
    let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
    let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
    let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
    let T := c2ThreeBlockTime u v
    let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁
    avg < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
    ∃ (Le : ℕ → ℝ → E) (νe : ℕ → ℝ → ℝ) (ρ : ℕ → ℝ),
      ∀ i < N₁ + 1 + N₂,
        ContDiff ℝ 1 (Le i) ∧ EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))) ∧
        ContDiff ℝ 1 (νe i) ∧ EqOn (νe i) ν (Icc (T i) (T (i + 1))) ∧ 0 < ρ i ∧
        let C : ℝ → ℝ → X := chartCorr (e i) (R i) (νe i) (Le i)
        let velC : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
        (∀ s : ℝ, |s| ≤ ρ i → ∀ t ∈ Icc (T i) (T (i + 1)), C s t ∈ (e i).source) ∧
        ContinuousOn (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        (∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ ∧ C 0 t = γ t ∧
          ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
        (∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
          HasDerivAt (fun r => (e i) (C s r)) (velC s t) t ∧
          ContDiffAt ℝ 1 (fun r => (e i) (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
          famDensity S (fun s t => C s t) s t ≤ -(-avg / 4) * s ^ 2) ∧
        (i = 0 → ∀ s : ℝ, |s| < ρ i → C s 0 = σ (u₀ + s • w)) := by sorry
