-- Prove2me | Theorems.hex_63.hex_85.Thm_SchurMultiplierRicci_isosceles_acute_obtuse_iff
-- name    : SchurMultiplierRicci.isosceles_acute_obtuse_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:13.523732+00:00
-- url     : https://prove2.me/theorems/6385dfff-51ba-5f7b-b6ba-da185185debe
-- title:
--   Isosceles acute obtuse iff: Theorem 5 (Exact Acute-vs-Obtuse Phase Transition at Right Angle `c = 0`):
-- statement:
--   Theorem 5 (Exact Acute-vs-Obtuse Phase Transition at Right Angle `c = 0`):
--       For `q > 0`, the obtuse branch `(q + p)/q` lies below the acute branch
--       `(q^2 + p^2)/(q(q + p))` (assuming `q + p > 0`) if and only if `p <= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.isosceles_acute_obtuse_iff` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L70-L86

theorem SchurMultiplierRicci.isosceles_acute_obtuse_iff (p q : Int) (hq : 0 < q) :
    (q + p) * (q + p) ≤ q * q + p * p ↔ p ≤ 0 := by sorry
