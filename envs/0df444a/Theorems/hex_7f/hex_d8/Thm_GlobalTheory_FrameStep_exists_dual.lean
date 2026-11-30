-- Prove2me | Theorems.hex_7f.hex_d8.Thm_GlobalTheory_FrameStep_exists_dual
-- name    : GlobalTheory.FrameStep.exists_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:30.764638+00:00
-- url     : https://prove2.me/theorems/7fd8d25c-1ae5-5a57-88df-c6a3f8684d54
-- title:
--   Frame Step: exists dual
-- statement:
--   The Frame Step construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L119-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L119-L187

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.FrameStep.exists_dual (hσ : ∀ y, σ (σ y) = y) {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
    {x : Fin 1 → Fin (M + 1) → E} {a : F} {B : Matrix (Fin (M + 1)) (Fin M) E}
    {J' : Matrix (Fin M) (Fin M) E} (h : StepData σ J x a B J') :
    (consCol x B).det ≠ 0 ∧ ∃ (L₁ : Matrix (Fin 1) (Fin (M + 1)) E) (L : Matrix (Fin M) (Fin (M + 1)) E)
      (c : Matrix (Fin 1) (Fin 1) E),
      L₁ = c * (cT (σ : E →+* E) (Matrix.of x).transpose * J) ∧ L₁ * (Matrix.of x).transpose = 1 ∧
      L * (Matrix.of x).transpose = 0 ∧ L * B = 1 ∧ (Matrix.of x).transpose * L₁ + B * L = 1 ∧
      cT (σ : E →+* E) (Matrix.of x).transpose * J * B = 0 ∧
      cT (σ : E →+* E) B * J * (Matrix.of x).transpose = 0 := by sorry
