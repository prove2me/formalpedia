-- Prove2me | Theorems.hex_bc.hex_68.Thm_GlobalTheory_TracelessSkewSpan_eq_zero_of_mem_of_I_smul_mem
-- name    : GlobalTheory.TracelessSkewSpan.eq_zero_of_mem_of_I_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:36.244805+00:00
-- url     : https://prove2.me/theorems/bc6878ca-1f42-4840-8743-5ecdc2f958e3
-- title:
--   Traceless Skew Span: eq zero of mem of I smul mem
-- statement:
--   The Traceless Skew Span construction uses the eq zero of mem of I smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L30-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L30-L54

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.TracelessSkewSpan
variable {r : ℕ}

theorem GlobalTheory.TracelessSkewSpan.eq_zero_of_mem_of_I_smul_mem {A Y : Matrix (Fin r) (Fin r) ℂ} (hA : A.det ≠ 0)
    (h1 : Y ∈ skewSub A) (h2 : Complex.I • Y ∈ skewSub A) : Y = 0 := by sorry
