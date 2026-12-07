-- Prove2me | Theorems.hex_97.hex_78.Thm_GlobalTheory_CompanionTheory_LFDual_ZRho_isCompact_shell
-- name    : GlobalTheory.CompanionTheory.LFDual.ZRho.isCompact_shell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:27.607031+00:00
-- url     : https://prove2.me/theorems/9778792e-0a1f-5ce6-a376-4f0cef00a029
-- title:
--   ZRho: is Compact shell
-- statement:
--   The ZRho construction uses the is Compact shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L40-L56

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFDual GlobalTheory.CompanionTheory.LFDual.ZRho
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFDual.ZRho.isCompact_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {τ : Fˣ | r ≤ (modulus (τ : F) : ℝ) ∧ (modulus (τ : F) : ℝ) ≤ R} := by sorry
