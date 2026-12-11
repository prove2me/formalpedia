-- Prove2me | Theorems.hex_6c.hex_31.Thm_QuantumBiologicalClocks_mul_sub_sq
-- name    : QuantumBiologicalClocks.mul_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:07:33.772036+00:00
-- url     : https://prove2.me/theorems/6c31075c-7ffa-5789-b89b-42de2af34507
-- title:
--   Mul sub sq (ARR-2026-4AVJK8AD7995J9QP)
-- statement:
--   Formalized theorem `QuantumBiologicalClocks.mul_sub_sq` from **Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperature Compensation** (`ARR-2026-4AVJK8AD7995J9QP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBiologicalClocks.lean` (`ARR-2026-4AVJK8AD7995J9QP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperatur", AIRR.SCIENCE record ARR-2026-4AVJK8AD7995J9QP, https://airr.science/papers/ARR-2026-4AVJK8AD7995J9QP/ — lean/QuantumBiologicalClocks.lean#L25-L36

theorem QuantumBiologicalClocks.mul_sub_sq (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by sorry
