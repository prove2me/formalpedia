-- Prove2me | Theorems.hex_81.hex_ff.Thm_GlobalTheory_SmoothLowKStable_smoothVec_apply
-- name    : GlobalTheory.SmoothLowKStable.smoothVec_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:58:24.268757+00:00
-- url     : https://prove2.me/theorems/81ff2bee-ab45-5287-87f2-2d358393ed64
-- title:
--   Smooth Low KStable: smooth Vec apply
-- statement:
--   The Smooth Low KStable construction uses the smooth Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestKTypeSmoothVectorsIsKStable.lean#L22-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestKTypeSmoothVectorsIsKStable.lean#L22-L87

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_3f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.SmoothLowKStable
open Formalism.MainNotions.S GlobalTheory.GardingVec

theorem GlobalTheory.SmoothLowKStable.smoothVec_apply {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hmul : ∀ g ∈ UJset ε, ∀ h ∈ UJset ε, σ (g * h) = σ g * σ h) {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (h : Pᴴ * Formalism.REAL.Jm ε * P = G) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ UJset ε) {v : H}
    (hv : Formalism.L2.Theta.SmoothVec {X | Xᴴ * G + G * X = 0} (fun g => σ (P * g * P⁻¹)) v) :
    Formalism.L2.Theta.SmoothVec {X | Xᴴ * G + G * X = 0} (fun g => σ (P * g * P⁻¹)) (σ k v) := by sorry
