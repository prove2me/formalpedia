-- Prove2me | Theorems.hex_4b.hex_12.Thm_GlobalTheory_InjHol_padZero_apply_of_lt
-- name    : GlobalTheory.InjHol.padZero_apply_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:07.211074+00:00
-- url     : https://prove2.me/theorems/4b122551-a347-56e6-83cd-0d126b316d5f
-- title:
--   Inj Hol: pad Zero apply of lt
-- statement:
--   The Inj Hol construction uses the pad Zero apply of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L12-L14

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.InjHol

theorem GlobalTheory.InjHol.padZero_apply_of_lt {m n : ℕ} (y : Fin m → ℂ) (i : Fin n) (h : (i : ℕ) < m) :
    padZero m n y i = y ⟨i, h⟩ := by sorry
