-- Prove2me | Theorems.hex_d0.hex_44.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_outer_eq
-- name    : GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.outer_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:27.376127+00:00
-- url     : https://prove2.me/theorems/d044299f-2472-5ccb-8852-da8e7dcd800d
-- title:
--   Maj Lg: outer eq
-- statement:
--   The Maj Lg construction uses the outer eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L241-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L241-L261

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

theorem GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.outer_eq (ψ : AddChar F Circle) {G : Fˣ × Fˣ → ENNReal} (hG : Measurable G) :
    ∫⁻ p, G (p.1, p.2.1) ∂mIw ψ =
      LFS.hG ψ (K2 F) * ∫⁻ a' : Fˣ, ∫⁻ b' : Fˣ, G (a', b') ∂multHaar F ∂multHaar F := by sorry
