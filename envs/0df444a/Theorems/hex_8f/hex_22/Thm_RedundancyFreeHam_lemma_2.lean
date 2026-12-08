-- Prove2me | Theorems.hex_8f.hex_22.Thm_RedundancyFreeHam_lemma_2
-- name    : RedundancyFreeHam.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:00.74156+00:00
-- url     : https://prove2.me/theorems/8f22ea16-6fd7-5e18-ad13-5c4a3c79ea82
-- title:
--   Lemma 2: $Z_{n,G}\le F_G(b,K)\,(1+C_{b,K}n^{-1/10})^N$
-- statement:
--   Let $t\le b$ be positive integers and $K=t^2/2$. There is a constant $C_{b,K}$, independent of $G$, $N$ and $n$, such that
--
--   $$Z_{n,G}\le F_G(b,K)\bigl(1+C_{b,K}n^{-1/10}\bigr)^N\qquad(48)$$
--
--   for every simple graph $G$ on $N$ vertices of maximum degree at most three (with admissible field elements and orientation, used both in $H_G$ and in the chord model) and every power of four $n\ge16$. This compares the quantum partition function with the positive chord model and gives the upper half of (53).
--
--   Differences from the source:
--   - generalization: a proper 4-colouring of G with a distinct nonzero field element per colour → any nonzero field elements α_v with α_u ≠ α_v on adjacent vertices (any number of distinct values); reason: Appendix C (p. 35) uses only that adjacent blocks carry different nonzero elements (α_u + α_v ≠ 0); every 4-colouring assignment is such a choice
--   - encoding: F_G(b, K) as a real number → the real part of the [0, ∞]-valued chord integral; reason: the integral is finite (at most the total Poisson mass), so the inequality is the same
-- source:
--   arXiv:2610.03697v1, Lemma 2, p. 16 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 2, Eq. (48), p. 16; Appendix C, pp. 35-38)

import Mathlib
import Definitions.hex_50.hex_a3.Def_RedundancyFreeHam_Chord

namespace RedundancyFreeHam

/-- **Lemma 2** (arXiv:2610.03697v1, p. 16; proved in Appendix C). For positive integers
`t ≤ b` (`K = t²/2`) there is a constant `C_{b,K}`, independent of `G`, `N` and `n`, such that
`Z_{n,G} ≤ F_G(b, K) (1 + C_{b,K} n^{−1/10})^N` for every simple graph `G` of maximum degree at most
three (with admissible field elements and orientation) and every power of four `n ≥ 16`. -/
theorem lemma_2 (t b : ℕ) (ht : 0 < t) (htb : t ≤ b) :
    ∃ C : ℝ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (s : ℕ) (α : Fin N → GF s)
      (ori : Fin N → Fin N → Bool), MaxDegLeThree G → GlassAdmissible G α ori → 16 ≤ 4 ^ s →
      glassZ s t b G α ori ≤
        (chordF G ori b ((t : ℝ) ^ 2 / 2)).toReal *
          (1 + C * ((4 : ℝ) ^ s) ^ (-(1 / 10 : ℝ))) ^ N := by sorry

end RedundancyFreeHam
