-- Prove2me | Theorems.hex_99.hex_28.Thm_GlobalTheory_CompanionTheory_LFFour_norm_pft_le
-- name    : GlobalTheory.CompanionTheory.LFFour.norm_pft_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:43.578532+00:00
-- url     : https://prove2.me/theorems/992818a0-4ca5-5147-97c4-35be862cd401
-- title:
--   LFFour: norm pft le
-- statement:
--   The LFFour construction uses the norm pft le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFourierTransformIdentity.lean#L159-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFourierTransformIdentity.lean#L159-L183

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
import Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFFour
open Ad3 Ad3.LFS Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFFour.norm_pft_le (ψ : AddChar F Circle) {Φ : Matrix (Fin 2) (Fin 3) F → ℂ} {M : ℤ} {B : ℝ}
    (hB : ∀ X, ‖Φ X‖ ≤ B) (hs : ∀ X, Φ X ≠ 0 → ∀ a b, X a b ∈ valBall F M)
    (k : Matrix (Fin 2) (Fin 2) F) (ξ : Fin 2 → F) :
    ‖pft ψ Φ k ξ‖ ≤ (vol2 ψ).real (bx (Fin 2) F M) * B := by sorry
