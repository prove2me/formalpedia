-- Prove2me | Theorems.hex_8d.hex_da.Thm_Young_Hybrid_prodChar_injective_left
-- name    : Young.Hybrid.prodChar_injective_left
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.175821+00:00
-- url     : https://prove2.me/theorems/8ddaa9f5-8212-55c0-a385-319f3b2658b8
-- title:
--   Product characters determine the left factor
-- statement:
--   If $\gcd(q,p)=1$ and $\chi\psi=\chi'\psi$ as characters modulo $qp$, then $\chi=\chi'$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L110-L113

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.prodChar_injective_left {q p : ℕ} [NeZero q] (hqp : Nat.Coprime q p)
    (ψ : DirichletCharacter ℂ p) {χ χ' : DirichletCharacter ℂ q}
    (h : prodChar χ ψ = prodChar χ' ψ) : χ = χ' := by sorry
