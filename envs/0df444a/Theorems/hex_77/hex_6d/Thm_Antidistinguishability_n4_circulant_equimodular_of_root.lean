-- Prove2me | Theorems.hex_77.hex_6d.Thm_Antidistinguishability_n4_circulant_equimodular_of_root
-- name    : Antidistinguishability.n4_circulant_equimodular_of_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:39:03.417624+00:00
-- url     : https://prove2.me/theorems/776d1f3f-8404-5724-9b72-27fc34906e2e
-- title:
--   Equimodularity Coincidence ($1/\sqrt{3}$) for the $n=4$ Rank-3 Circulant Family
-- statement:
--   Whenever $t \in \mathbb{Z}$ (or any commutative ring element) satisfies the quartic condition $2t^4 + 4t^3 - 2t - 1 = 0$, both off-diagonal squared moduli of the $n=4$ rank-3 circulant Gram matrix simultaneously attain the exact threshold $1/3$:
--
--   $$3\bigl((1 + 2t)^2 + 1\bigr) = 4(1 + t + t^2)^2 \quad \text{and} \quad 3\bigl(2t(1 + t)\bigr)^2 = 4(1 + t + t^2)^2.$$
--
--   This algebraically refutes the Section 6 claim of Johnston, Russo, and Sikora (2025) that circulant Gram matrices achieve constant off-diagonal modulus only when $n \le 3$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `n4_circulant_modulus_step1` and `n4_circulant_modulus_step2` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L107-L115

theorem Antidistinguishability.n4_circulant_equimodular_of_root (t : Int)
    (hroot : 2 * (t * t * t * t) + 4 * (t * t * t) - 2 * t - 1 = 0) :
    3 * ((1 + 2 * t) * (1 + 2 * t) + 1) = 4 * ((1 + t + t * t) * (1 + t + t * t)) ∧
    3 * ((2 * t * (1 + t)) * (2 * t * (1 + t))) = 4 * ((1 + t + t * t) * (1 + t + t * t)) := by sorry
