-- Prove2me | Theorems.hex_b6.hex_b5.Thm_GlobalTheory_SymNorm_hC_of
-- name    : GlobalTheory.SymNorm.hC_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:19:57.414881+00:00
-- url     : https://prove2.me/theorems/b6b5311b-d43c-5650-a33a-c1762d26c6eb
-- title:
--   Sym Norm: h C of
-- statement:
--   The Sym Norm construction uses the h C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L238-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L238-L255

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

theorem GlobalTheory.SymNorm.hC_of {ρ κ : ℕ} (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (a : Fin n → Fin n → k) (M : GL (Fin n) k)
    (hM : ∀ h ∈ unipSym k n ρ κ, ψ (edgeVal ρ κ a (M * h * M⁻¹)) = ψ (edgeVal ρ κ a h))
    (p q : Fin n) (hpq : Prec ρ κ p q) :
    esum ρ κ a (M : Matrix (Fin n) (Fin n) k) ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) p q =
      if symEdge ρ κ p q then a p q else 0 := by sorry
