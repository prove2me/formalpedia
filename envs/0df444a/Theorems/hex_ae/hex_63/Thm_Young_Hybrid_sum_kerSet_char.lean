-- Prove2me | Theorems.hex_ae.hex_63.Thm_Young_Hybrid_sum_kerSet_char
-- name    : Young.Hybrid.sum_kerSet_char
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.37907+00:00
-- url     : https://prove2.me/theorems/ae63912c-d72e-59f2-bd3e-fc10ebe1f9aa
-- title:
--   Orthogonality on K_m
-- statement:
--   **Orthogonality on $K_m$**: $Σ_{u \in  K_m} \psi (u) = |K_m| \cdot  1[cond \psi  \mid  m]$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimDetect`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PrimDetect.lean#L54-L84

import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]

theorem Young.Hybrid.sum_kerSet_char (ψ : DirichletCharacter ℂ q) {m : ℕ} (hm : m ∣ q) :
    ∑ u ∈ kerSet q m, ψ u = if ψ.conductor ∣ m then ((kerSet q m).card : ℂ) else 0 := by sorry
