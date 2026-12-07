-- Prove2me | Theorems.hex_af.hex_0e.Thm_Antidistinguishability_n5_universal_three_eighths_identity
-- name    : Antidistinguishability.n5_universal_three_eighths_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:41:56.754481+00:00
-- url     : https://prove2.me/theorems/af0ec740-c4a1-5a78-bfed-de73549daa46
-- title:
--   Universal $3/8$ Squared-Modulus Identity for the $n=5$ Rank-3 Circulant Family
-- statement:
--   For every $t \in \mathbb{Z}$, the average squared off-diagonal overlap of the one-parameter rank-3 circulant family at $n = 5$ is identically equal to $3/8$, expressed in denominator-cleared integer form as:
--
--   $$4\Bigl(2\bigl((1 + t)^4 + 1 + t^4\bigr) - \bigl((1 + t)^2 + t^2(1 + t)^2 + t^2\bigr)\Bigr) \;=\; 12\,(1 + t + t^2)^2.$$
--
--   Combined with the $\sqrt{5}$-cancellation identity (`n5_sqrt5_cancellation_poly`), this proves that at the roots of $p_5(t) = 0$ every off-diagonal overlap has exact modulus $\sqrt{3/8} = \sqrt{(5-2)/(2\cdot 5 - 2)}$, saturating Corollary 5.4 of Johnston, Russo, and Sikora (2025).
--
--   **Formalization Note** Standalone zero-Mathlib polynomial identity over `Int` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L144-L179

theorem Antidistinguishability.n5_universal_three_eighths_identity (t : Int) :
    4 * (2 * ((1 + t) * (1 + t) * (1 + t) * (1 + t) + 1 + t * t * t * t)
        - ((1 + t) * (1 + t) + t * t * ((1 + t) * (1 + t)) + t * t))
      = 12 * ((1 + t + t * t) * (1 + t + t * t)) := by sorry
