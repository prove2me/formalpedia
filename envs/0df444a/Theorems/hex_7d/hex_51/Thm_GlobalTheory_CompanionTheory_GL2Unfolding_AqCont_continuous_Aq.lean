-- Prove2me | Theorems.hex_7d.hex_51.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_continuous_Aq
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.AqCont.continuous_Aq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:00.640837+00:00
-- url     : https://prove2.me/theorems/7d514c48-7a6d-544b-adfc-9608c31b40f4
-- title:
--   Aq Cont: continuous Aq
-- statement:
--   The Aq Cont construction uses the continuous Aq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOuterZetaIntegrand.lean#L40-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOuterZetaIntegrand.lean#L40-L62

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.AqCont
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Unfolding.AqCont.continuous_Aq : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ),
  Continuous W₀ → Continuous W' → Continuous (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2) →
  Continuous (Aq ψ W₀ W' Φ s) := by sorry
