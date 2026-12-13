-- Prove2me | Theorems.hex_68.hex_d1.Thm_ElliottHalberstam_largeSieve_characters_inv
-- name    : ElliottHalberstam.largeSieve_characters_inv
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:36:37.570714+00:00
-- url     : https://prove2.me/theorems/68d16afc-5cd4-59aa-8adf-d1cddd9f15d2
-- title:
--   The large sieve for characters (form with χ⁻¹(−n))
-- statement:
--   For $Q \ge 1$, $M \in \mathbb{Z}$, $N \in \mathbb{N}$ and complex $a_0, \dots, a_{N-1}$,
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{n<N} a_n\,\chi^{-1}\big(-(M+n)\big)\Big|^2 \le (4N + 5Q^2 + 4)\sum_{n<N}|a_n|^2,$$
--   where $\sum^*$ runs over primitive characters modulo $q$.
--
--   _Role:_ the form of the large sieve that comes directly out of the Gauss sum identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L300-L311

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.largeSieve_characters_inv {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
