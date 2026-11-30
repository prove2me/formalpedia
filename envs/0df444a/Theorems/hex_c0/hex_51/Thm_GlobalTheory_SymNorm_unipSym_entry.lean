-- Prove2me | Theorems.hex_c0.hex_51.Thm_GlobalTheory_SymNorm_unipSym_entry
-- name    : GlobalTheory.SymNorm.unipSym_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:47:33.200247+00:00
-- url     : https://prove2.me/theorems/c0515c13-edb0-5804-8a8b-9e555124f53c
-- title:
--   Sym Norm: unip Sym entry
-- statement:
--   The Sym Norm construction uses the unip Sym entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L172-L179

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

theorem GlobalTheory.SymNorm.unipSym_entry {ρ κ : ℕ} {g : GL (Fin n) k} (hg : g ∈ unipSym k n ρ κ) {i j : Fin n} (h : ¬ Prec ρ κ i j) :
    (g : Matrix (Fin n) (Fin n) k) i j = (1 : Matrix (Fin n) (Fin n) k) i j := by sorry
