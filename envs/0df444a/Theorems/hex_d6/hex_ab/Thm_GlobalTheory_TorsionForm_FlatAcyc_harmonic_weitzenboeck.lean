-- Prove2me | Theorems.hex_d6.hex_ab.Thm_GlobalTheory_TorsionForm_FlatAcyc_harmonic_weitzenboeck
-- name    : GlobalTheory.TorsionForm.FlatAcyc.harmonic_weitzenboeck
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:24.146744+00:00
-- url     : https://prove2.me/theorems/d6ab5117-80f9-47c1-bf2a-acdb5a490dae
-- title:
--   Flat Acyc: harmonic weitzenboeck
-- statement:
--   The Flat Acyc construction uses the harmonic weitzenboeck property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicSectionLaplacian.lean#L15-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicSectionLaplacian.lean#L15-L66

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZeroStatement
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetricStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutationStatement
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacian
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.harmonic_weitzenboeck {g : ℕ} (G K : Matrix (Fin g) (Fin g) ℂ) (hKG : Kᵀ * G = 2)
    (ψ : (Fin g → ℂ) → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hdd : ∀ z a c, d10 (fun z' => d01 ψ z' (ev c)) z (ev a) = -(π : ℂ) * K a c)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : ContDiff ℝ 2 f) (hharm : ∀ z, fibreOp G ψ f z = 0)
    (z : Fin g → ℂ) (S : Finset (Fin (0 + 0 + g))) :
    ∑ a, ∑ c, G a c * (d10 (fun z' => d01 (fun z'' => f z'' S) z' (ev c)) z (ev a) +
      d10 ψ z (ev a) * d01 (fun z'' => f z'' S) z (ev c)) = 2 * π * S.card * f z S := by sorry
