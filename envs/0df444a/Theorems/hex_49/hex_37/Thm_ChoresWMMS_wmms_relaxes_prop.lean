-- Prove2me | Theorems.hex_49.hex_37.Thm_ChoresWMMS_wmms_relaxes_prop
-- name    : ChoresWMMS.wmms_relaxes_prop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:40:43.276138+00:00
-- url     : https://prove2.me/theorems/4937d42c-eae9-5224-aede-d0b0f4926422
-- title:
--   WMMS basics: $\mathrm{WMMS}_i\ge w_i v_i(M)$, PROP implies WMMS, PROP may fail, scale invariance
-- statement:
--   This collects the basic facts stated with the definition of WMMS (Section 2.1, p. 5).
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and non-negative costs. Recall that
--   $$\mathrm{WMMS}_i=w_i\cdot\min_{A}\max_{j}\frac{v_i(A_j)}{w_j}.$$
--   An allocation is PROP if $v_i(A_i)\le w_i\,v_i(M)$ for every agent $a_i$.
--
--   1. If the weights are normalized ($\sum_j w_j=1$), then $\mathrm{WMMS}_i\ge w_i\,v_i(M)$ for every agent ("It is clear that $\mathrm{WMMS}_i\ge w_i\cdot v_i(M)$").
--   2. Consequently, with normalized weights every PROP allocation is WMMS-fair: WMMS relaxes PROP.
--   3. PROP is often impossible. If there are at least two agents and a single item, with positive cost to everyone, then no allocation is PROP.
--   4. The definition of WMMS does not require normalized weights. Multiplying all weights by a constant $c>0$ leaves every $\mathrm{WMMS}_i$ unchanged.
--
--   **Formalization Note.** Item 4 compares $I$ with the instance whose weights are $c\,w_j$ and whose costs are unchanged. $\mathrm{WMMS}_i$ is `WMMS I i`, and "WMMS-fair" is `IsApproxWMMS I 1`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, p. 5: 'achieving PROP is often impossible; for example, if a single item with non-zero cost must be allocated between two agents ...'; 'It is clear that WMMS_i >= w_i * v_i(M) and thus WMMS relaxes the requirement of PROP. It is worth noting that the definition of WMMS does not require the weights to be normalized.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_relaxes_prop {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    (I.Normalized → ∀ i, I.w i * I.cost i univ ≤ WMMS I i) ∧
    (I.Normalized → ∀ A : M → N,
      (∀ i, I.cost i (bundle A i) ≤ I.w i * I.cost i univ) → IsApproxWMMS I 1 A) ∧
    (I.Normalized → 2 ≤ Fintype.card N → Fintype.card M = 1 → (∀ i e, 0 < I.v i e) →
      ∀ A : M → N, ¬ ∀ i, I.cost i (bundle A i) ≤ I.w i * I.cost i univ) ∧
    (∀ c : ℝ, 0 < c → ∀ i, WMMS (⟨fun j => c * I.w j, I.v⟩ : Instance N M) i = WMMS I i) := by sorry

end ChoresWMMS
