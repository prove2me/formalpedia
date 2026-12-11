-- Prove2me | Theorems.hex_9a.hex_cb.Thm_QuantumBiologicalClocks_T23_book_taylor_coeff_strictly_positive
-- name    : QuantumBiologicalClocks.T23_book_taylor_coeff_strictly_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:09:08.325502+00:00
-- url     : https://prove2.me/theorems/9acb70bc-1312-50aa-8137-fd8445594f2d
-- title:
--   T23 book taylor coeff strictly positive
-- statement:
--   T23: Erdős "Book" telescopic Taylor coefficient for (artanh(r)/r)*(1 - r^2/3): 3*(2k-1) - (2k+1) = 4*(k-1) > 0 for all k >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBiologicalClocks.T23_book_taylor_coeff_strictly_positive` from `lean/QuantumBiologicalClocks.lean` (`ARR-2026-4AVJK8AD7995J9QP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperatur", AIRR.SCIENCE record ARR-2026-4AVJK8AD7995J9QP, https://airr.science/papers/ARR-2026-4AVJK8AD7995J9QP/ — lean/QuantumBiologicalClocks.lean#L296-L298

theorem QuantumBiologicalClocks.T23_book_taylor_coeff_strictly_positive (k : Int) (hk : 2 ≤ k) :
    3 * (2 * k - 1) - (2 * k + 1) = 4 * (k - 1) ∧ 0 < 4 * (k - 1) := by sorry
