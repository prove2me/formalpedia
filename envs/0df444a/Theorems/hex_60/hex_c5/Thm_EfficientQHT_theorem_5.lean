-- Prove2me | Theorems.hex_60.hex_c5.Thm_EfficientQHT_theorem_5
-- name    : EfficientQHT.theorem_5
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:25:59.380961+00:00
-- url     : https://prove2.me/theorems/60c5157c-23ef-5114-9d0b-1296d92b8818
-- title:
--   Theorem 5 · Three quadratic phases on the sampled subspace
-- statement:
--   Let $N=\lfloor\eta M/\log M\rfloor$ with $M=2^q$. For sufficiently large $q$ and $|t|\le\pi/2$, compress the error of the momentum–position–momentum factorization to the span of the first $N$ sampled Hermite vectors. Its operator norm is at most $e^{-N/2}$. The bilinear unit-ball test specifies the orthogonal compression without assuming orthogonality of the sampled vectors. The two coefficients are $\tan(t/2)/2$ and $\sin(t)/2$.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §3, Theorem 5 and the projector preceding Lemma 7

import Mathlib
import Definitions.hex_13.hex_67.Def_EfficientQHT_Oscillator
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.theorem_5 :
    ∃ (η : ℝ) (q₀ : ℕ), 0 < η ∧ ∀ q : ℕ, q₀ ≤ q →
      let N := ⌊η*(2:ℝ)^q / Real.log ((2:ℝ)^q)⌋₊
      let S := Submodule.span ℂ (Set.range (fun k : Fin N => discreteHermiteKet q k))
      ∀ t : ℝ, |t| ≤ Real.pi/2 →
        let A := NormedSpace.exp ((-Complex.I * (Real.tan (t/2) / 2 : ℝ)) • (momentum q ^ 2))
        let B := NormedSpace.exp ((-Complex.I * (Real.sin t / 2 : ℝ)) • (position q ^ 2))
        ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
          ‖inner ℂ x (act (evolve q t - A * B * A) y)‖ ≤ Real.exp (-(N:ℝ)/2) := by sorry
