-- Prove2me | Theorems.hex_59.hex_2b.Thm_QuantumMorphogenesis_T14_radical_upper_bound
-- name    : QuantumMorphogenesis.T14_radical_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:16:06.567682+00:00
-- url     : https://prove2.me/theorems/592b1db5-a207-59d9-8927-6d71b3765de0
-- title:
--   T14 radical upper bound: T14: Exact upper bound on the equal-decay dispersion radical:
-- statement:
--   T14: Exact upper bound on the equal-decay dispersion radical:
--       4*(a + u)*(b - u) <= (a + b)^2 with equality iff 2*u = b - a!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMorphogenesis.T14_radical_upper_bound` from `lean/QuantumMorphogenesis.lean` (`ARR-2026-4ZTB1WN1HX9JST5G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Morphogenesis: Equal-Diffusion Lindblad-Turing Instability, Exact Reactivity-Dispersion Equivalence, and Bloch-Ball Pattern Formation", AIRR.SCIENCE record ARR-2026-4ZTB1WN1HX9JST5G, https://airr.science/papers/ARR-2026-4ZTB1WN1HX9JST5G/ — lean/QuantumMorphogenesis.lean#L242-L248

theorem QuantumMorphogenesis.T14_radical_upper_bound (a b u : Int) :
    4 * ((a + u) * (b - u)) ≤ (a + b) * (a + b) := by sorry
