-- Prove2me | Theorems.hex_b4.hex_93.Thm_Young_Hybrid_largeSieve_family
-- name    : Young.Hybrid.largeSieve_family
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.995807+00:00
-- url     : https://prove2.me/theorems/b493364e-a923-5a58-8744-110da9488299
-- title:
--   Large sieve for the family chi*theta
-- statement:
--   **The large sieve for the family $\chi \theta $.** For $Q, k \ge  1$, $\sum _{q \le  Q, (q,k)=1} (q/\varphi (q)) \sum *_{\chi  mod q} \sum _{\theta  mod k} |\sum _{n<N} a_n \chi (M+n) \theta (M+n)|^2 \le  (4N + 5Q^2k + 4) \sum _{n<N} |a_n|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Discrete`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean#L307-L344

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

open Finset ElliottHalberstam
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.largeSieve_family {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
