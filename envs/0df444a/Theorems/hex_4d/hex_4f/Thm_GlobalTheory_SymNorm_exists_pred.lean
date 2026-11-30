-- Prove2me | Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SymNorm_exists_pred
-- name    : GlobalTheory.SymNorm.exists_pred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:06.284208+00:00
-- url     : https://prove2.me/theorems/4d4f4de6-0d4c-494b-bc3f-02c26fe89948
-- title:
--   Sym Norm: exists pred
-- statement:
--   The Sym Norm construction uses the exists pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L33-L44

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

theorem GlobalTheory.SymNorm.exists_pred {ρ κ : ℕ} (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ) (a : Fin n) (ha : 1 ≤ ht ρ κ a.val) :
    ∃ c : Fin n, Prec ρ κ c.val a.val ∧ ht ρ κ a.val ≤ ht ρ κ c.val + 1 := by sorry
