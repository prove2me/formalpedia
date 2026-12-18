-- Prove2me | Theorems.hex_70.hex_77.Thm_DepolGaussianAux_lemma_II_2_eta_pos
-- name    : DepolGaussianAux.lemma_II_2_eta_pos
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:16:56.250485+00:00
-- url     : https://prove2.me/theorems/70773174-e184-51a5-81b4-26744938225f
-- title:
--   Literal conjunct of Lemma II.2 (lemma_II_2_eta_pos)
-- statement:
--   Literal second conjunct of Lemma II.2: when $\eta>0$,
--   $$p_N=\frac{m_{M,N}}{\eta}\bigl(a^{\lambda_1+1}b^{\lambda_2}-
--   a^{\lambda_2}b^{\lambda_1+1}\bigr),$$
--   where $\lambda_1=(M+N)/2$ and $\lambda_2=(M-N)/2$. This is one of three open
--   obligations obtained by splitting Lemma II.2 at its top-level conjunction.
-- source:
--   Ahmed, Bhalerao, Lee, Leditzky, Leung, Schaeffer and Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, Lemma II.2, p.12; definitions from DepolGaussian_Operators and DepolGaussian_Qubits.

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussianAux

open DepolGaussian

/-- Literal conjunct of Lemma II.2. -/
theorem lemma_II_2_eta_pos (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    0 < η → p = ((multN M N : ℝ) / η *
        (a ^ (l1 + 1) * b ^ l2 - a ^ l2 * b ^ (l1 + 1)) : ℝ) := by sorry

end DepolGaussianAux
