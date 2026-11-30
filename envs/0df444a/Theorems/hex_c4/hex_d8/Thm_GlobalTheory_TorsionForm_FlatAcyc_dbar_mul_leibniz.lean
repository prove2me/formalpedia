-- Prove2me | Theorems.hex_c4.hex_d8.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_mul_leibniz
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_mul_leibniz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:35:29.495815+00:00
-- url     : https://prove2.me/theorems/c4d8195e-c2a9-43b9-991b-44b3eea0e330
-- title:
--   Flat Acyc: dbar mul leibniz
-- statement:
--   The Flat Acyc construction uses the dbar mul leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L190-L195

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_mul_leibniz {φ ψ : V → ℂ} {P : V} (hφ : DifferentiableAt ℝ φ P)
    (hψ : DifferentiableAt ℝ ψ P) (v : V) :
    d01 (fun Q => φ Q * ψ Q) P v = d01 φ P v * ψ P + φ P * d01 ψ P v := by sorry
