-- Prove2me | Theorems.hex_6b.hex_14.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_inner_eq_zero_of_lt
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.inner_eq_zero_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:53.561104+00:00
-- url     : https://prove2.me/theorems/6b14926b-0898-51ea-85f6-ff6d05a94535
-- title:
--   Damped Whittaker Gauge: inner eq zero of lt
-- statement:
--   The Damped Whittaker Gauge construction uses the inner eq zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L12-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L12-L46

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.inner_eq_zero_of_lt {ψ : AddChar F Circle} (hψ : IsStd ψ) {f : (Fin 2 → F) → ℂ} {N : ℤ}
    (hinv : ∀ x, ∀ b ∈ GodementSectionLocal.box F N, f (x + b) = f x) (h : Fˣ) (u : F)
    (hh : N < ord (h : F)) :
    ∫ x, f ![u, (h : F) * x] * (ψ (-x) : ℂ) ∂selfDualMeasure ψ = 0 := by sorry
