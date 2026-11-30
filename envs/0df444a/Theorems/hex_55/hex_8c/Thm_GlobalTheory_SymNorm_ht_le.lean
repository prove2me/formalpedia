-- Prove2me | Theorems.hex_55.hex_8c.Thm_GlobalTheory_SymNorm_ht_le
-- name    : GlobalTheory.SymNorm.ht_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:24:31.693801+00:00
-- url     : https://prove2.me/theorems/558cf439-e68a-5ab5-b4dc-5f4e184f58d9
-- title:
--   Sym Norm: ht le
-- statement:
--   The Sym Norm construction uses the ht le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L97-L109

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

theorem GlobalTheory.SymNorm.ht_le (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ) (hXY : X * Y = 1)
    (hP' : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → Y i p * X q j = 0) :
    ∀ d : ℕ, ∀ i a : Fin n, X i a ≠ 0 → d ≤ ht ρ κ i → d ≤ ht ρ κ a := by sorry
