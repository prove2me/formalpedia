-- Prove2me | Theorems.hex_ba.hex_15.Thm_UpperTheory_Reformulated_B_BlockConjugation_exists_common_eigenline
-- name    : UpperTheory.Reformulated.B.BlockConjugation.exists_common_eigenline
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:24.224323+00:00
-- url     : https://prove2.me/theorems/ba154607-da2a-4ada-ba91-fa8f91b1c7d9
-- title:
--   Block Conjugation: exists common eigenline
-- statement:
--   The Block Conjugation construction uses the exists common eigenline property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BlockConjugation.lean#L48-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BlockConjugation.lean#L48-L161

import Mathlib
import Definitions.hex_c5.hex_f2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.BlockConjugation.exists_common_eigenline :
    ∀ {H k : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : Field k] [inst_3 : TopologicalSpace k]
      [IsTopologicalRing k] {n : ℕ} (r : H →* GL (Fin (n + (1 : ℕ))) k) (κ : Fin (n + (1 : ℕ)) → H →* kˣ)
      (v : Fin (n + (1 : ℕ)) → k),
      Continuous (⇑r : H → GL (Fin (n + (1 : ℕ))) k) →
        v ≠ (0 : Fin (n + (1 : ℕ)) → k) →
          (∀ (g : H),
              (↑((r : H → GL (Fin (n + (1 : ℕ))) k) g) : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k).mulVec v =
                (↑((κ (0 : Fin (n + (1 : ℕ))) : H → kˣ) g) : k) • v) →
            ∃ (p : GL (Fin (n + (1 : ℕ))) k) (r₁ : H →* GL (Fin (n + (1 : ℕ))) k) (r' : H →* GL (Fin n) k),
              (∀ (g : H), (r₁ : H → GL (Fin (n + (1 : ℕ))) k) g = p * (r : H → GL (Fin (n + (1 : ℕ))) k) g * p⁻¹) ∧
                Continuous (⇑r₁ : H → GL (Fin (n + (1 : ℕ))) k) ∧
                  Continuous (⇑r' : H → GL (Fin n) k) ∧
                    (∀ (g : H) (i : Fin n),
                        (↑((r₁ : H → GL (Fin (n + (1 : ℕ))) k) g) : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k) i.succ
                            (0 : Fin (n + (1 : ℕ))) =
                          (0 : k)) ∧
                      (∀ (g : H),
                          (↑((r₁ : H → GL (Fin (n + (1 : ℕ))) k) g) : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k)
                              (0 : Fin (n + (1 : ℕ))) (0 : Fin (n + (1 : ℕ))) =
                            (↑((κ (0 : Fin (n + (1 : ℕ))) : H → kˣ) g) : k)) ∧
                        (∀ (g : H) (i j : Fin n),
                            (↑((r₁ : H → GL (Fin (n + (1 : ℕ))) k) g) : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k)
                                i.succ j.succ =
                              (↑((r' : H → GL (Fin n) k) g) : Matrix (Fin n) (Fin n) k) i j) ∧
                          ((UpperTheory.Reformulated.B.BlockConjugation.HasFlag r' fun (i : Fin n) ↦ κ i.succ) → UpperTheory.Reformulated.B.BlockConjugation.HasFlag r κ) := by sorry
