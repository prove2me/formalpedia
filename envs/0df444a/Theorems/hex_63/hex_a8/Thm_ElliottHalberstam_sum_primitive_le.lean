-- Prove2me | Theorems.hex_63.hex_a8.Thm_ElliottHalberstam_sum_primitive_le
-- name    : ElliottHalberstam.sum_primitive_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:36:26.44964+00:00
-- url     : https://prove2.me/theorems/63a83adc-d5ab-5fe8-808e-eba9caa2398f
-- title:
--   The contribution of one modulus to the large sieve for characters
-- statement:
--   For $M \in \mathbb{Z}$, $N \in \mathbb{N}$ and complex $a_0, \dots, a_{N-1}$,
--   $$q \mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{n<N} a_n\,\chi^{-1}\big(-(M+n)\big)\Big|^2 \le \varphi(q)\sum_{\substack{0 \le b < q\\(b,q)=1}}\Big|\sum_{n<N} a_n\, e\Big(-(M+n)\frac bq\Big)\Big|^2,$$
--   where $\sum^*$ runs over primitive characters modulo $q$ and $e(x) = e^{2\pi i x}$.
--
--   _Role:_ links the large sieve for characters to the additive large sieve, one modulus at a time.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L264-L295

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
open scoped Classical

theorem ElliottHalberstam.sum_primitive_le (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      q.totient * ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q))‖ ^ 2 := by sorry
