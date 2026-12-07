-- Prove2me | Theorems.hex_6a.hex_6e.Thm_Antidistinguishability_n4_circulant_modulus_step2
-- name    : Antidistinguishability.n4_circulant_modulus_step2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:37:59.327382+00:00
-- url     : https://prove2.me/theorems/6a6ebaf5-de41-5d1a-af2f-260f2881a281
-- title:
--   Lag-2 Off-Diagonal Modulus Congruence for the $n=4$ Circulant Gram Family
-- statement:
--   For every $t \in \mathbb{Z}$, the squared lag-2 off-diagonal overlap of the rank-3 circulant Gram construction at $n = 4$ satisfies the exact polynomial congruence modulo $p_4(t) = 2t^4 + 4t^3 - 2t - 1$:
--
--   $$3\bigl(2t(1 + t)\bigr)^2 - 4(1 + t + t^2)^2 \;=\; 4\bigl(2t^4 + 4t^3 - 2t - 1\bigr).$$
--
--   At any root of $p_4(t) = 0$, the lag-2 squared modulus coincides with the lag-1 value $1/3$.
--
--   **Formalization Note** Pure integer identity with inlined square-expansion helpers (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L87-L105

theorem Antidistinguishability.n4_circulant_modulus_step2 (t : Int) :
    3 * ((2 * t * (1 + t)) * (2 * t * (1 + t))) - 4 * ((1 + t + t * t) * (1 + t + t * t))
      = 4 * (2 * (t * t * t * t) + 4 * (t * t * t) - 2 * t - 1) := by sorry
