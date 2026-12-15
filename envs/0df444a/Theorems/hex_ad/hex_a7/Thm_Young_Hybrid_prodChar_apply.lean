-- Prove2me | Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
-- name    : Young.Hybrid.prodChar_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:56.857689+00:00
-- url     : https://prove2.me/theorems/ada7e341-16f7-58d4-b1a3-5ad3aef6d744
-- title:
--   Value of a product character
-- statement:
--   For Dirichlet characters $\chi \bmod q$ and $\psi \bmod p$, the product character $\chi\psi \bmod qp$ satisfies $(\chi\psi)(n)=\chi(n)\psi(n)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L29-L40

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.prodChar_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar χ ψ n = χ n * ψ n := by sorry
