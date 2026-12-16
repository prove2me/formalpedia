-- Prove2me | Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_measurable_cntOver
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.measurable_cntOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:18:57.501483+00:00
-- url     : https://prove2.me/theorems/caa634a6-1d0b-54b0-83f0-e1556ac14875
-- title:
--   Crofton: measurable cnt Over
-- statement:
--   The Crofton construction uses the measurable cnt Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L127-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L127-L147

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_12.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open TopologicalSpace
variable {m n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.measurable_cntOver : ∀ (n m : ℕ) (S : Set (EuclideanSpace ℂ (Fin n))), IsSigmaCompact S →
    Measurable (fun p : (Fin m → Fin n → ℂ) × EuclideanSpace ℂ (Fin m) => cntOver S p.1 p.2) := by sorry
