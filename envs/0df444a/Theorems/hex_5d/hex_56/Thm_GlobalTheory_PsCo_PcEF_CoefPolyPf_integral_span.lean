-- Prove2me | Theorems.hex_5d.hex_56.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_integral_span
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.integral_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:01.585108+00:00
-- url     : https://prove2.me/theorems/5d56cddf-e461-5056-9e01-8606d9acd927
-- title:
--   Coef Poly Pf: integral span
-- statement:
--   The Coef Poly Pf construction uses the integral span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L90-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L90-L113

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.integral_span {Φ : Mat n → KG ε → ℂ} (hΦ : Φ ∈ Submodule.span ℂ (Gen (ε := ε))) (c : KG ε → ℂ)
    (hc : Continuous c) :
    (∀ k, Continuous (Φ k)) ∧ ∃ Q : Poly n, ∀ k, ∫ h, Φ k h * c h ∂(muK ε) = ev k Q := by sorry
