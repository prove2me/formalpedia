-- Prove2me | Theorems.hex_7e.hex_ac.Thm_GlobalTheory_ArchUniq_SchrLip_norm_iteratedFDeriv_cexp_affine
-- name    : GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_cexp_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:47.787311+00:00
-- url     : https://prove2.me/theorems/7eac0537-782a-55fc-878b-59560af4bd05
-- title:
--   Schr Lip: norm iterated FDeriv cexp affine
-- statement:
--   The Schr Lip construction uses the norm iterated FDeriv cexp affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L12-L31

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_cexp_affine (L : V →L[ℝ] ℂ) (κ : ℂ) (i : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ i (fun x => Complex.exp (L x + κ)) y‖ ≤ ‖L‖ ^ i * ‖Complex.exp (L y + κ)‖ := by sorry
