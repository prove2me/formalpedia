-- Prove2me | Theorems.hex_58.hex_7e.Thm_ElliottHalberstam_EPsi_le_primitive
-- name    : ElliottHalberstam.EPsi_le_primitive
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:02.77942+00:00
-- url     : https://prove2.me/theorems/587ea756-7a70-5823-b765-904f13924745
-- title:
--   One modulus: E_ψ(x; q) in terms of primitive characters
-- statement:
--   For $q \ge 1$ and real $x$,
--   $$E_\psi(x;q) \le \frac{1}{\varphi(q)}\sum_{\chi \ne \chi_0}|\psi(x,\chi^*)| + q\log\lfloor x\rfloor,$$
--   where $\chi^*$ is the primitive character inducing $\chi$ and $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$.
--
--   _Role:_ the single-modulus reduction to primitive characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Reduction.lean#L37-L72

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.EPsi_le_primitive {q : ℕ} [NeZero q] (x : ℝ) :
    EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
      q * Real.log (⌊x⌋₊ : ℝ) := by sorry
