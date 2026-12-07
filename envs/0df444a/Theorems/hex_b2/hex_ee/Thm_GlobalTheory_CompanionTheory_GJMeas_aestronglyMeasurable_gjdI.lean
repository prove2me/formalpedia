-- Prove2me | Theorems.hex_b2.hex_ee.Thm_GlobalTheory_CompanionTheory_GJMeas_aestronglyMeasurable_gjdI
-- name    : GlobalTheory.CompanionTheory.GJMeas.aestronglyMeasurable_gjdI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:08.509035+00:00
-- url     : https://prove2.me/theorems/b2ee8dfe-38e2-5f25-9a83-b7ebbbe185a4
-- title:
--   GJMeas: aestrongly Measurable gjd I
-- statement:
--   The GJMeas construction uses the aestrongly Measurable gjd I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableGodementJacquetDual.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableGodementJacquetDual.lean#L129-L137

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJMeas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJMeas.aestronglyMeasurable_gjdI : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    IsStd ψ → ∀ (ω : Fˣ →* ℂˣ) (G : (Fˣ →* ℂˣ) → ℂ → ℂ) (V' : Submodule ℂ (GL (Fin 2) F → ℂ)),
    IsUnit1 ω → WhT ψ⁻¹ ω G V' → ∀ W ∈ V', ∀ μ : Fˣ →* ℂˣ, IsUnit1 μ → ∀ Φ, SB2 Φ → ∀ s : ℂ,
    AEStronglyMeasurable (gjdI ψ Φ W ω μ s) (LFS.hG ψ) := by sorry
