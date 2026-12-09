-- Prove2me | Theorems.hex_7c.hex_6a.Thm_KPathBorderedSporadicCore_thm3_sporadic_nullity_divisor_and_twin_core
-- name    : KPathBorderedSporadicCore.thm3_sporadic_nullity_divisor_and_twin_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:58:08.804421+00:00
-- url     : https://prove2.me/theorems/7c6a882b-6af5-589a-a1e8-e5f1c26ba529
-- title:
--   Thm3 sporadic nullity divisor and twin core: ! ### Theorem 3: Sporadic-Nullity Divisor Families & Constant 2x2 Matrix Core
-- statement:
--   ! ### Theorem 3: Sporadic-Nullity Divisor Families & Constant 2x2 Matrix Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathBorderedSporadicCore.thm3_sporadic_nullity_divisor_and_twin_core` from `src/lean/KPathBorderedSporadicCore.lean` (`ARR-2026-1MYBD9BZHQ82J9YN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Even-k Bordered Sylvester Congruence, Rank-1 h x h Kernel Shifts, and Arithmetic Classification of Sporadic Nullities of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-1MYBD9BZHQ82J9YN, https://airr.science/papers/ARR-2026-1MYBD9BZHQ82J9YN/ â€” src/lean/KPathBorderedSporadicCore.lean#L198-L264

theorem KPathBorderedSporadicCore.thm3_sporadic_nullity_divisor_and_twin_core (a d : Nat) (hd : d ≥ 3) (hodd : d % 2 = 1) :
    -- (1) Odd-k divisor family: h = 2*a*d, k = h + 1; r1 = (d-1)*h < L_k = 2*k*h when a >= 1
    (a ≥ 1 → (d - 1) * (2 * a * d) < 2 * (2 * a * d + 1) * (2 * a * d)) ∧
    -- (2) Constant 2x2 determinant in Matrix Determinant Lemma for Branch 1b:
    --     det([[0, -1], [-1, -1]]) = 0*(-1) - (-1)*(-1) = -1
    ((0 : Int) * (-1) - (-1) * (-1) = -1) ∧
    -- (3) Even-k positive-determinant divisor family: k = 2*a*d, P_k = k*(k-1);
    --     (d-1)*k < P_k whenever a >= 1 (since d <= k - 1)
    (a ≥ 1 → (d - 1) * (2 * a * d) < (2 * a * d) * (2 * a * d - 1)) ∧
    -- (4) Even-k (k+4)-divisor family boundary condition:
    --     If k = 2*d - 4 (the 2d = k+4 boundary), then d' = d - 2 satisfies k = 2*d'
    --     and (d - 1)*(k - 4) + 2 = (d' - 1)*k - 2 (collision with singular locus!)
    (d ≥ 5 → (d - 1) * ((2 * d - 4) - 4) + 2 = ((d - 2) - 1) * (2 * d - 4) - 2) ∧
    -- (5) Exact parity: (d - 1) is even for every odd d >= 3
    ((d - 1) % 2 = 0) := by sorry
