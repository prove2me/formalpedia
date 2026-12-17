-- Prove2me | Theorems.hex_7a.hex_36.Thm_Young_Hybrid_sum_cPrim_mul
-- name    : Young.Hybrid.sum_cPrim_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:35.393217+00:00
-- url     : https://prove2.me/theorems/7a3680d6-1fbb-5c2e-826e-da138567cc77
-- title:
--   Lemma 4.5, detection
-- statement:
--   **Lemma 4.5, detection**: $Σ_u c(u) \psi (u) = 1[\psi  primitive]$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimDetect`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PrimDetect.lean#L91-L147

import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]
open scoped Classical

theorem Young.Hybrid.sum_cPrim_mul (ψ : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, cPrim q u * ψ u = if ψ.IsPrimitive then 1 else 0 := by sorry
