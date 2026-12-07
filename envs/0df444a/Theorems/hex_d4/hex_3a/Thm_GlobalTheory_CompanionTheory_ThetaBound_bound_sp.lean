-- Prove2me | Theorems.hex_d4.hex_3a.Thm_GlobalTheory_CompanionTheory_ThetaBound_bound_sp
-- name    : GlobalTheory.CompanionTheory.ThetaBound.bound_sp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:55.850408+00:00
-- url     : https://prove2.me/theorems/d43acb1f-47c3-5201-ad51-64c442fc7a54
-- title:
--   Theta Bound: bound sp
-- statement:
--   The Theta Bound construction uses the bound sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L106-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L106-L159

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CompanionTheory.ThetaBound.bound_sp (h2 : Module.finrank ℚ K = 2) (c : HeckeCharacter K) (v : Pl) (w₁ w₂ : PlK K)
    [h₁ : w₁.asIdeal.LiesOver v.asIdeal] [h₂ : w₂.asIdeal.LiesOver v.asIdeal] (Φ : Qv v × Qv v → ℂ)
    (hne : w₁ ≠ w₂) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) (g₀ : GL (Fin 2) (Qv v))
    (T : Set (Qv v)ˣ) (hT : IsCompact T) : ∃ (B : ℝ) (N : ℕ), N ≠ 0 ∧
      ∀ τ ∈ T, ∀ ξ : K,
        ‖GL2LocalData.piS (GP.psiF v)⁻¹ (cAt c v w₁) g₀ (fun x => Φ (x * ((τ : Qv v), ((τ⁻¹ : (Qv v)ˣ) : Qv v))))
                     (dg1 v w₁ ξ, dg1 v w₂ ξ)‖ ≤ B ∧
        (GL2LocalData.piS (GP.psiF v)⁻¹ (cAt c v w₁) g₀ (fun x => Φ (x * ((τ : Qv v), ((τ⁻¹ : (Qv v)ˣ) : Qv v))))
                     (dg1 v w₁ ξ, dg1 v w₂ ξ) ≠ 0 →
          ∀ w : PlK K, w.asIdeal.LiesOver v.asIdeal → algebraMap K (Kv K w) ((N : K) * ξ) ∈ 𝒪[Kv K w]) := by sorry
