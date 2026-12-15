-- Prove2me | Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
-- name    : Young.Hybrid.char_natCast_eq_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:56.39663+00:00
-- url     : https://prove2.me/theorems/77c7d897-25b6-5de1-84a5-cc7c2ec27c1e
-- title:
--   Dirichlet characters vanish off the units
-- statement:
--   If $\chi$ is a Dirichlet character modulo $q$ and $\gcd(n,q)\ne1$, then $\chi(n)=0$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L25-L27

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.char_natCast_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : ¬ Nat.Coprime n q) : χ n = 0 := by sorry
