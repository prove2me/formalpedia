-- Prove2me | Theorems.hex_69.hex_57.Thm_GlobalTheory_SymNorm_pattern
-- name    : GlobalTheory.SymNorm.pattern
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:46:31.099011+00:00
-- url     : https://prove2.me/theorems/69577eac-3070-5577-ae8b-5dfef496e858
-- title:
--   Sym Norm: pattern
-- statement:
--   The Sym Norm construction uses the pattern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L111-L116

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
variable {ρ κ : ℕ} {X Y : Matrix (Fin n) (Fin n) k}

theorem GlobalTheory.SymNorm.pattern (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ) (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hP : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → X i p * Y q j = 0)
    (hP' : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → Y i p * X q j = 0)
    (i a : Fin n) (h : X i a ≠ 0) :
    i.val = a.val ∨ Prec ρ κ i a ∨ (i.val = ρ ∧ a.val = ρ + κ) ∨ (i.val = ρ + κ ∧ a.val + 1 = ρ + κ) := by sorry
