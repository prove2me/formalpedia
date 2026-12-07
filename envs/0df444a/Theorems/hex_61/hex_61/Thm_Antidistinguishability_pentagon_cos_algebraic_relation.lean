-- Prove2me | Theorems.hex_61.hex_61.Thm_Antidistinguishability_pentagon_cos_algebraic_relation
-- name    : Antidistinguishability.pentagon_cos_algebraic_relation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:42:46.386025+00:00
-- url     : https://prove2.me/theorems/61615da1-9ef9-5d82-9b5c-30f694d5862a
-- title:
--   Chebyshev Quadratic Relation for $\cos(2\pi/5)$ ($(4c + 1)^2 = 5$)
-- statement:
--   Whenever $c$ satisfies $4c^2 + 2c - 1 = 0$ (the minimal polynomial of $c = \cos(2\pi/5)$), we have the exact algebraic identity:
--
--   $$(4c + 1)^2 \;=\; 5.$$
--
--   This links the 5-cycle Fourier character $\cos(2\pi/5) = (\sqrt{5} - 1)/4$ to the exact $\mathbb{Q}(\sqrt{5})$ arithmetic used in the $n = 5$ circulant Gram construction.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L181-L191

theorem Antidistinguishability.pentagon_cos_algebraic_relation (c : Int) (hc : 4 * (c * c) + 2 * c - 1 = 0) :
    (4 * c + 1) * (4 * c + 1) = 5 := by sorry
