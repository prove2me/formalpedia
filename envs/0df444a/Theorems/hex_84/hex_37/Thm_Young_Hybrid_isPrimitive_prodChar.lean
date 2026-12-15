-- Prove2me | Theorems.hex_84.hex_37.Thm_Young_Hybrid_isPrimitive_prodChar
-- name    : Young.Hybrid.isPrimitive_prodChar
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.194135+00:00
-- url     : https://prove2.me/theorems/8437f531-d7cf-521e-9f37-464dd38702f6
-- title:
--   Product of primitive characters to coprime moduli is primitive
-- statement:
--   **The product of primitive characters to coprime moduli is primitive.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L59-L94

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.isPrimitive_prodChar {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p)
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ p} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) : (prodChar χ ψ).IsPrimitive := by sorry
