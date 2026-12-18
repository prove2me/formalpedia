-- Prove2me | Theorems.hex_c5.hex_61.Thm_DepolGaussianAux_lemma_II_2_closed
-- name    : DepolGaussianAux.lemma_II_2_closed
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:15:39.718639+00:00
-- url     : https://prove2.me/theorems/c561c85e-ef7a-5c27-8305-9cae9b200a25
-- title:
--   Literal conjunct of Lemma II.2 (lemma_II_2_closed)
-- statement:
--   Literal first conjunct of Lemma II.2: the sector probability
--   $$p_N=\operatorname{Tr}\bigl[\Pi_\lambda D_\eta^{\otimes M}(\rho)\bigr]$$
--   equals $m_{M,N}(ab)^{\lambda_2}q_N$, with $a=(1+\eta)/2$, $b=(1-\eta)/2$ and
--   $q_N=\sum_{k=0}^N a^{N-k}b^k$. This is one of three open obligations obtained by
--   splitting Lemma II.2 at its top-level conjunction.
-- source:
--   Ahmed, Bhalerao, Lee, Leditzky, Leung, Schaeffer and Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, Lemma II.2, p.12; definitions from DepolGaussian_Operators and DepolGaussian_Qubits.

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussianAux

open DepolGaussian

/-- Literal conjunct of Lemma II.2. -/
theorem lemma_II_2_closed (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    p = ((multN M N : ℝ) * (a * b) ^ l2 *
        ∑ k ∈ Finset.range (N + 1), a ^ (N - k) * b ^ k : ℝ) := by sorry

end DepolGaussianAux
