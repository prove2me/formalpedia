-- Prove2me | Theorems.hex_b3.hex_f7.Thm_DepolGaussianAux_lemma_II_2_eta_zero
-- name    : DepolGaussianAux.lemma_II_2_eta_zero
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:17:40.985553+00:00
-- url     : https://prove2.me/theorems/b3f7ff3f-9fd8-567f-8acb-469a9d654adc
-- title:
--   Literal conjunct of Lemma II.2 (lemma_II_2_eta_zero)
-- statement:
--   Literal third conjunct of Lemma II.2: when $\eta=0$,
--   $$p_N=m_{M,N}\frac{N+1}{2^M}.$$
--   This is one of three open obligations obtained by splitting Lemma II.2 at its
--   top-level conjunction.
-- source:
--   Ahmed, Bhalerao, Lee, Leditzky, Leung, Schaeffer and Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, Lemma II.2, p.12; definitions from DepolGaussian_Operators and DepolGaussian_Qubits.

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussianAux

open DepolGaussian

/-- Literal conjunct of Lemma II.2. -/
theorem lemma_II_2_eta_zero (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    η = 0 → p = ((multN M N : ℝ) * (N + 1) / 2 ^ M : ℝ) := by sorry

end DepolGaussianAux
