-- Prove2me | Theorems.hex_8f.hex_e0.Thm_QuantumBiologicalClocks_T22_small_affinity_tur_coeff
-- name    : QuantumBiologicalClocks.T22_small_affinity_tur_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:09:02.173551+00:00
-- url     : https://prove2.me/theorems/8fe014dc-0cba-55ce-828e-60ae163b51f3
-- title:
--   T22 small affinity tur coeff: T22: Exact small-affinity quadratic TUR coefficient numerator: 4*(q+p) - 3*(3q+p) = -(5q - p)
-- statement:
--   T22: Exact small-affinity quadratic TUR coefficient numerator: 4*(q+p) - 3*(3q+p) = -(5q - p)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBiologicalClocks.T22_small_affinity_tur_coeff` from `lean/QuantumBiologicalClocks.lean` (`ARR-2026-4AVJK8AD7995J9QP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperatur", AIRR.SCIENCE record ARR-2026-4AVJK8AD7995J9QP, https://airr.science/papers/ARR-2026-4AVJK8AD7995J9QP/ — lean/QuantumBiologicalClocks.lean#L290-L292

theorem QuantumBiologicalClocks.T22_small_affinity_tur_coeff (p q : Int) :
    4 * (q + p) - 3 * (3 * q + p) = -(5 * q - p) := by sorry
