-- Prove2me | Theorems.hex_a1.hex_4a.Thm_GlobalTheory_CompanionTheory_WhitLin_norm_inner_le
-- name    : GlobalTheory.CompanionTheory.WhitLin.norm_inner_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:43.556023+00:00
-- url     : https://prove2.me/theorems/a14acb0b-0e51-5ff3-93b1-9e152824ad87
-- title:
--   Whit Lin: norm inner le
-- statement:
--   The Whit Lin construction uses the norm inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L103-L119

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhitLin.norm_inner_le {Φ : (Fin 2 → F) → ℂ} {ψ : AddChar F Circle} (ν : Measure F)
    [ν.IsAddHaarMeasure] {M B : ℤ} (hM : ∀ x, Φ x ≠ 0 → x ∈ box F M) {C : ℝ}
    (hC : ∀ x, ‖Φ x‖ ≤ C) (h : Fˣ) (hh : ord (h : F) < B) :
    ‖∫ x, Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ) ∂ν‖ ≤ C * ν.real (valBall F (M - B)) := by sorry
