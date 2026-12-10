-- Prove2me | Theorems.hex_5c.hex_94.Thm_SchurMultiplierRicci_cross_polytope_edge_reproduction
-- name    : SchurMultiplierRicci.cross_polytope_edge_reproduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:49.319901+00:00
-- url     : https://prove2.me/theorems/5c94775a-aaff-55eb-a0f2-c0e03bf19f3b
-- title:
--   Cross polytope edge reproduction: Theorem 11 (Exact `beta_r` Edge-Reproduction & Antipodal Linearity Identity):
-- statement:
--   Theorem 11 (Exact `beta_r` Edge-Reproduction & Antipodal Linearity Identity):
--       For every pair of signs `sa, sb in {-1, +1}`:
--       (1) `L_{ab} = (1/2)(I - sa*sb*(e_a e_b^T + e_b e_a^T))` reproduces `sa e_a - sb e_b`
--           identically (`2 L v = 2 v`);
--       (2) Summing the two non-antipodal operators `L(e_a, +e_b) + L(e_a, -e_b)` yields
--           the antipodal identity operator `I_r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.cross_polytope_edge_reproduction` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L133-L144

theorem SchurMultiplierRicci.cross_polytope_edge_reproduction (sa sb : Int)
    (hsa : sa * sa = 1) (hsb : sb * sb = 1) :
    sa - (sa * sb) * (-sb) = 2 * sa ∧
    (-sb) - (sa * sb) * sa = 2 * (-sb) ∧
    (-sa * 1) + (-sa * (-1)) = 0 := by sorry
