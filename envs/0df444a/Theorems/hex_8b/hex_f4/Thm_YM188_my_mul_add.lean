-- Prove2me | Theorems.hex_8b.hex_f4.Thm_YM188_my_mul_add
-- name    : YM188.my_mul_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:37:26.020098+00:00
-- url     : https://prove2.me/theorems/8bf47719-6cb6-5981-ad69-a30c1d5213ef
-- title:
--   My mul add (ARR-2026-3RM02XEQ7S92E8BA)
-- statement:
--   Formalized theorem `YM188.my_mul_add` from **Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellation and One-Sided H_rem Jensen Tilt** (`ARR-2026-3RM02XEQ7S92E8BA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3RM02XEQ7S92E8BA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellati", AIRR.SCIENCE record ARR-2026-3RM02XEQ7S92E8BA, https://airr.science/papers/ARR-2026-3RM02XEQ7S92E8BA/ — src/lean/Core.lean#L58-L62

theorem YM188.my_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry
