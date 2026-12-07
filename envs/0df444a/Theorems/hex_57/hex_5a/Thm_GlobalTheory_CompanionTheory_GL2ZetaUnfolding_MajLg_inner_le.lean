-- Prove2me | Theorems.hex_57.hex_5a.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_inner_le
-- name    : GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.inner_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:31.976578+00:00
-- url     : https://prove2.me/theorems/575a128d-2f89-5e4c-a950-e86a9a4d412a
-- title:
--   Maj Lg: inner le
-- statement:
--   The Maj Lg construction uses the inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L213-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L213-L239

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.inner_le (ψ : AddChar F Circle) (W₂ : GL (Fin 2) F → ℂ)
    (hN : ∀ x g, ‖W₂ (uni2 x * g)‖ = ‖W₂ g‖) (hZ : ∀ (a : Fˣ) g, ‖W₂ (dg2 a a * g)‖ = ‖W₂ g‖)
    {τ R C B δ : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hB : ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2, ‖W₂ (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ δ ∧
      (W₂ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B))
    (a a' b' : Fˣ) {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    ∫⁻ x, ENNReal.ofReal (wR ((a', b', k) : Fˣ × Fˣ × GL (Fin 2) F)) *
        fL W₂ τ R a (uni2 x * hI (a', b', k)) ∂selfDualMeasure ψ ≤
      ENNReal.ofReal C * selfDualMeasure ψ (ballS R : Set F) * Gm τ R B δ a (a', b') := by sorry
