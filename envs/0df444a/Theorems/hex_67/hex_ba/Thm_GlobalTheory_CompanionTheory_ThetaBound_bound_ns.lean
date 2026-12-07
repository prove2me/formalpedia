-- Prove2me | Theorems.hex_67.hex_ba.Thm_GlobalTheory_CompanionTheory_ThetaBound_bound_ns
-- name    : GlobalTheory.CompanionTheory.ThetaBound.bound_ns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:33:07.817495+00:00
-- url     : https://prove2.me/theorems/67ba7d68-4ade-5849-bd81-1a88d347661a
-- title:
--   Theta Bound: bound ns
-- statement:
--   The Theta Bound construction uses the bound ns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L161-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L161-L187

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
open Filter Topology ValuativeRel
open GroundTheory.Global.AdicLiesOver
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.ThetaBound.bound_ns (h2 : Module.finrank ℚ K = 2) (c : HeckeCharacter K) (v : Pl) (w : PlK K)
    [h : w.asIdeal.LiesOver v.asIdeal] (σ : Kv K w ≃ₐ[Qv v] Kv K w) (η : (Qv v)ˣ →* ℂˣ) (Φ : Kv K w → ℂ)
    (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) (hσ : σ ≠ AlgEquiv.refl)
    (hη : ∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg (Kv K w) (a : Qv v))
    (hΦ : Φ ∈ GL2LocalData.SBc (Qv v) (Kv K w) (localChar c w)) (g₀ : GL (Fin 2) (Qv v))
    (hp : ∃ t : (Kv K w)ˣ, Algebra.norm (Qv v) (t : Kv K w) = (g₀.val).det) :
    ∃ (B : ℝ) (N : ℕ), N ≠ 0 ∧ ∀ ξ : K,
      ‖GL2LocalData.piG (GP.psiF v)⁻¹ σ (selfDualMeasure (GL2LocalData.chE (Kv K w) (GP.psiF v)⁻¹))
                   (GL2LocalData.lamE (Kv K w) (GP.psiF v)⁻¹ η) (localChar c w) g₀ Φ (algebraMap K (Kv K w) ξ)‖ ≤ B ∧
      (GL2LocalData.piG (GP.psiF v)⁻¹ σ (selfDualMeasure (GL2LocalData.chE (Kv K w) (GP.psiF v)⁻¹))
                   (GL2LocalData.lamE (Kv K w) (GP.psiF v)⁻¹ η) (localChar c w) g₀ Φ (algebraMap K (Kv K w) ξ) ≠ 0 →
        ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → algebraMap K (Kv K w') ((N : K) * ξ) ∈ 𝒪[Kv K w']) := by sorry
