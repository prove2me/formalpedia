-- Prove2me | Theorems.hex_a4.hex_00.Thm_GlobalTheory_CompanionTheory_GJTwo_lintegral_cell
-- name    : GlobalTheory.CompanionTheory.GJTwo.lintegral_cell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:00.059728+00:00
-- url     : https://prove2.me/theorems/a4003b10-5007-52d5-8f53-ada843d646af
-- title:
--   GJTwo: lintegral cell
-- statement:
--   The GJTwo construction uses the lintegral cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralGL2EqFiberCoordinates.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralGL2EqFiberCoordinates.lean#L50-L73

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJTwo.lintegral_cell (hm : GJm1) {ψ : AddChar F Circle} (hψ : IsStd ψ)
    (f : GL (Fin 2) F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂LFS.hG ψ =
      ∫⁻ p, (cellU F).indicator (fun p => f (cellPsi p) * (cellD p : ℝ≥0∞)) p ∂cM ψ := by sorry
