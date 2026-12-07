-- Prove2me | Theorems.hex_cc.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_value_at_point
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.value_at_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:59.090008+00:00
-- url     : https://prove2.me/theorems/ccbbce2a-62d7-512e-acfa-374dd739aca1
-- title:
--   CPoint: value at point
-- statement:
--   The CPoint construction uses the value at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLinePAdicFrame.lean#L72-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLinePAdicFrame.lean#L72-L338

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_95.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmTypeValuationEmbeddingStatement
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrderValuationCompareStatement
import Definitions.hex_ec.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalarsStatement
import Definitions.hex_1a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeStableUnderActionStatement
import Definitions.hex_d7.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocalStatement
import Definitions.hex_11.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeActionToResidueStatement
import Definitions.hex_db.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeCoordsToResidueStatement
import Definitions.hex_bd.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescendsStatement
import Definitions.hex_1c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TiedActionComposeResidueMapStatement
import Definitions.hex_90.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedBasesChangeByBlockMatricesStatement
import Definitions.hex_07.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedBasisSpansEigenspaceStatement
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResidueHodgeLatticeAdaptedBasisStatement
import Definitions.hex_84.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializeHodgeLatticeEigenbasisStatement
import Definitions.hex_48.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializeHodgeLatticeEigenFrameStatement
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiLinearCombinationDetStatement
import Definitions.hex_70.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BasisOfSubmoduleIffUniqueCoordsStatement
import Definitions.hex_86.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CpIntegersValuationRingStatement
import Definitions.hex_f4.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldEmbeddingsIntoCpIntegralStatement
import Definitions.hex_e1.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CpEmbeddingFactorsThroughComplexStatement
import Definitions.hex_a6.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmConjugationCompatComplexConjStatement
import Definitions.hex_da.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrPointEigenFrameReductionStatement
import Definitions.hex_5c.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrPointComponentEigenReductionStatement
import Definitions.hex_de.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRingStatement
import Definitions.hex_aa.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmIntegersRegularAtComponentStatement
import Definitions.hex_7a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationLatticeBasisStatement
import Definitions.hex_5d.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSumStatement
import Definitions.hex_6d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasisStatement
import Definitions.hex_39.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrSpecializationEigenFrameStatement
import Definitions.hex_c3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicFrame
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint
set_option maxHeartbeats 4000000

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.value_at_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ) (ϖ : O) (p : Nat.Primes) (κ : c.F →+* ℂ_[p]) (φ : FrameFn Xo c) (𝓗 : HodgeLat Z.M.lat Z.ρ H.bar (D.p + D.q)) (σ : E →+* Z.Ω) (v : Fin D.p → Z.V) (w : Fin D.q → Z.V) (u : Fin (D.p + D.q) → Z.V × Module.Dual Z.Ω Z.V) (α κ' : Z.Ω) (M : ℕ) (a : ℤ), τ (H.rt : E) = H.rt0 → Irreducible ϖ → Function.Injective β → (∀ x : c.F, ‖κ x‖ ≤ 1 ↔ x ∈ β.range) → (∀ b : 𝓞 E, σ (b : E) = Z.inc (tauIn c τ b)) → LinearIndependent Z.Ω v → Submodule.span Z.Ω (Set.range v) = HT.eigSp Z.ρ σ → LinearIndependent Z.Ω w → Submodule.span Z.Ω (Set.range w) = eigSp Z.ρ (Z.inc.comp (tauIn c (ComplexEmbedding.conjugate τ))) → IsAdapted 𝓗.ρH σ v w u → 0 < M → (∀ x, OrderAt (detLat (𝓗.quot σ) u) (α / κ') (Z.inc (β ϖ)) M a x) → κ' ≠ 0 → Represents Y U τ Z.M (α • exteriorPower.ιMulti Z.Ω D.p v) (κ' • exteriorPower.ιMulti Z.Ω D.q w) φ → IsLineFn U τ φ → ∃ t : ℝ, HasFinNorm U τ φ p κ t := by sorry
