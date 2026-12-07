-- Prove2me | Theorems.hex_4b.hex_27.Thm_GlobalTheory_CompanionTheory_GJHaar_lintegral_subst
-- name    : GlobalTheory.CompanionTheory.GJHaar.lintegral_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:25.581619+00:00
-- url     : https://prove2.me/theorems/4b27ae28-3adb-5da9-b3fc-90acd82b2530
-- title:
--   GJHaar: lintegral subst
-- statement:
--   The GJHaar construction uses the lintegral subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L92-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L92-L111

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJHaar.lintegral_subst (ψ : AddChar F Circle) {v : F} (hv : v ≠ 0) (u : F) (K : F → F → ℝ≥0∞) :
    ∫⁻ b, ∫⁻ a, K b a ∂selfDualMeasure ψ ∂selfDualMeasure ψ =
      ∫⁻ x, ∫⁻ y, K (x * v) (y / v + x * u) ∂selfDualMeasure ψ ∂selfDualMeasure ψ := by sorry
