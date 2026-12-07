-- Prove2me | Theorems.hex_b9.hex_03.Thm_GlobalTheory_FormHtLower_formHeight_zero_ge
-- name    : GlobalTheory.FormHtLower.formHeight_zero_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:59:30.484617+00:00
-- url     : https://prove2.me/theorems/b903f259-8c56-56c9-b331-610db72a4572
-- title:
--   Form Ht Lower: form Height zero ge
-- statement:
--   The Form Ht Lower construction uses the form Height zero ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L350-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L350-L399

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory GlobalTheory.ChowHt
open GlobalTheory GlobalTheory.FormHtLower

theorem GlobalTheory.FormHtLower.formHeight_zero_ge {K : Type} [Field K] [NumberField K] {B N n : ℕ} (hN : 0 < N) {w : Matrix (Fin N) (Fin n) K}
    (hw : Submodule.span K (Set.range w.col) = ⊤) {A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ σ, (A σ).det ≠ 0)
    {Λ : ℝ} (hΛ : ∀ k σ, frameNorm (A σ) (fun j => σ (w j k)) ≤ Λ) (e : ℕ) :
    ∀ (a : Fin B → ℕ) (f : MvPolynomial (Fin B × Fin N) K), f ≠ 0 → IsMultiHomogeneous a f → ∑ i, a i = e →
      -(e * (Real.log Λ + (harmonic (N - 1) : ℝ) / 2)) ≤ formHeight 0 w A f := by sorry
