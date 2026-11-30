-- Prove2me | Theorems.hex_d9.hex_98.Thm_GlobalTheory_CurvRemainder_re_form_comb_nonneg
-- name    : GlobalTheory.CurvRemainder.re_form_comb_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:58.047036+00:00
-- url     : https://prove2.me/theorems/d998ee40-c807-427f-b111-00231c959e12
-- title:
--   Curv Remainder: re form comb nonneg
-- statement:
--   The Curv Remainder construction uses the re form comb nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L31-L36

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.re_form_comb_nonneg {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (x : n → ℂ) :
    0 ≤ (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) x x).re := by sorry
