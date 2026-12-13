-- Prove2me | Theorems.hex_97.hex_00.Thm_ElliottHalberstam_sum_EPsi_le_primitive
-- name    : ElliottHalberstam.sum_EPsi_le_primitive
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:13.913568+00:00
-- url     : https://prove2.me/theorems/9700dd6d-b5a1-52fc-811f-88e86c1e2769
-- title:
--   Reduction of Σ E_ψ(x; q) to primitive characters
-- statement:
--   For real $x$ and $Q \in \mathbb{N}$,
--   $$\sum_{q=1}^{Q}E_\psi(x;q) \le \Big(\sum_{k=1}^{Q}\frac{1}{\varphi(k)}\Big)\sum_{d=2}^{Q}\frac{1}{\varphi(d)}\mathop{{\sum}^{*}}\limits_{\chi \bmod d}|\psi(x,\chi)| + Q^2\log\lfloor x\rfloor,$$
--   where $\sum^*$ runs over primitive characters and $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$.
--
--   _Role:_ the standard reduction that lets the large sieve for primitive characters be applied.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Reduction.lean#L75-L100

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_EPsi_le_primitive (x : ℝ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by sorry
