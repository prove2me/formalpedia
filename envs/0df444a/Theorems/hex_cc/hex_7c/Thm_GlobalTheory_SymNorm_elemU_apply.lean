-- Prove2me | Theorems.hex_cc.hex_7c.Thm_GlobalTheory_SymNorm_elemU_apply
-- name    : GlobalTheory.SymNorm.elemU_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:18.240716+00:00
-- url     : https://prove2.me/theorems/cc7c18a8-9f31-4308-8c1b-7db970c5e811
-- title:
--   Sym Norm: elem U apply
-- statement:
--   The Sym Norm construction uses the elem U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L146-L148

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

theorem GlobalTheory.SymNorm.elemU_apply (p q : Fin n) (hpq : p ≠ q) (s : k) (i j : Fin n) :
    ((elemU p q hpq s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j =
      (1 : Matrix (Fin n) (Fin n) k) i j + single p q s i j := by sorry
