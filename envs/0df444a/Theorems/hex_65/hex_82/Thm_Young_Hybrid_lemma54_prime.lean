-- Prove2me | Theorems.hex_65.hex_82.Thm_Young_Hybrid_lemma54_prime
-- name    : Young.Hybrid.lemma54_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:02.850899+00:00
-- url     : https://prove2.me/theorems/65827cb6-4a6b-5f09-83a3-8191e99222e7
-- title:
--   Young's Lemma 5.4, epsilon form
-- statement:
--   **Young's Lemma 5.4**, $\ll _\varepsilon $ form: $S_\gamma  \le  C_\varepsilon  M^\varepsilon  \Delta _\Theta (Q, k, T, M) (\|\gamma ⁽¹⁾\|^2 + \|\gamma ⁽^2⁾\|^2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Lemma54`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54.lean#L237-L261

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.lemma54_prime {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {Q T M D : ℝ} {k : ℕ}, 0 ≤ D →
    YoungBound Θ Q k T M D → ∀ γ₁ γ₂ : ℕ × ℕ → ℂ,
      bilinSum Θ Q k T M γ₁ γ₂ ≤ C * M ^ ε * D *
        (∑ x ∈ pairs M, ‖γ₁ x‖ ^ 2 + ∑ x ∈ pairs M, ‖γ₂ x‖ ^ 2) := by sorry
