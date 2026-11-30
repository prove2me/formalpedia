-- Prove2me | Theorems.hex_b2.hex_7b.Thm_PauliMixedness_Randomized_Aux_fourierCoeff_eq_sum
-- name    : PauliMixedness.Randomized.Aux.fourierCoeff_eq_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:16.795388+00:00
-- url     : https://prove2.me/theorems/b27bd67b-61d1-5bb5-859c-b8340d9b81bb
-- title:
--   Fourier coefficient of a cube distribution as a character sum
-- statement:
--   For a probability distribution $p$ on $\mathbb F_2^N$ and $S\subseteq[N]$, the Fourier coefficient used throughout the source satisfies
--
--   $$a_S=\sum_{x\in\mathbb F_2^N}p(x)\,\chi_S(x),\qquad \chi_S(x)=\prod_{j\in S}(-1)^{x_j}.$$
--
--   **Formalization Note** The platform coefficient is the uniform-expectation Fourier transform applied to the density $2^Np$ at the indicator vector of $S$; this lemma unfolds that normalization.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, §3.5 pp.11-12

import Definitions.hex_98.hex_04.Def_PauliMixedness_Randomized_CubeFourier

namespace PauliMixedness.Randomized.Aux

/-- §3.5: the Fourier coefficient a_S = Σ_x p(x) χ_S(x). -/
theorem fourierCoeff_eq_sum (N : ℕ) (p : PMF (Cube N)) (S : Finset (Fin N)) :
    fourierCoeff p S = ∑ x : Cube N, mass p x * chi S x := by sorry

end PauliMixedness.Randomized.Aux
