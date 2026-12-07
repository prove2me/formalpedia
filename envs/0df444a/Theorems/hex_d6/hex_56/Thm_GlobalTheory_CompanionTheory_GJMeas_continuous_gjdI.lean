-- Prove2me | Theorems.hex_d6.hex_56.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_gjdI
-- name    : GlobalTheory.CompanionTheory.GJMeas.continuous_gjdI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:33.412483+00:00
-- url     : https://prove2.me/theorems/d656ae38-0417-5126-9509-903b9d0f24cf
-- title:
--   GJMeas: continuous gjd I
-- statement:
--   The GJMeas construction uses the continuous gjd I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableGodementJacquetDual.lean#L115-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableGodementJacquetDual.lean#L115-L127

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

theorem GlobalTheory.CompanionTheory.GJMeas.continuous_gjdI (ψ : AddChar F Circle) (hψ : Continuous ψ)
    (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (hΦ : SB2 Φ) (W : GL (Fin 2) F → ℂ) (hW : Continuous W)
    (ω μ : Fˣ →* ℂˣ) (hω : Continuous ω) (hμ : Continuous μ) (s : ℂ) :
    Continuous (gjdI ψ Φ W ω μ s) := by sorry
