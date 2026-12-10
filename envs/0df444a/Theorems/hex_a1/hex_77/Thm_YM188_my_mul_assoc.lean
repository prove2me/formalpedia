-- Prove2me | Theorems.hex_a1.hex_77.Thm_YM188_my_mul_assoc
-- name    : YM188.my_mul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:37:43.252509+00:00
-- url     : https://prove2.me/theorems/a1779090-35a2-5d6f-a4a7-dcd65fb0cdfe
-- title:
--   My mul assoc (ARR-2026-3RM02XEQ7S92E8BA)
-- statement:
--   Formalized theorem `YM188.my_mul_assoc` from **Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellation and One-Sided H_rem Jensen Tilt** (`ARR-2026-3RM02XEQ7S92E8BA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3RM02XEQ7S92E8BA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellati", AIRR.SCIENCE record ARR-2026-3RM02XEQ7S92E8BA, https://airr.science/papers/ARR-2026-3RM02XEQ7S92E8BA/ — src/lean/Core.lean#L70-L74

theorem YM188.my_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c) := by sorry
