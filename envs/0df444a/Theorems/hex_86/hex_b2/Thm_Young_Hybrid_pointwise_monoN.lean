-- Prove2me | Theorems.hex_86.hex_b2.Thm_Young_Hybrid_pointwise_monoN
-- name    : Young.Hybrid.pointwise_monoN
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:03.955987+00:00
-- url     : https://prove2.me/theorems/86b2dc07-5db1-5976-9d61-4fdf3d02e4db
-- title:
--   Pointwise inequality behind Young's Lemma 2.1
-- statement:
--   The pointwise inequality behind Lemma 2.1.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L196-L273

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}
open scoped Classical

theorem Young.Hybrid.pointwise_monoN {Q N P : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hP : 1 < P) (Ps : Finset ℕ)
    (hprime : ∀ p ∈ Ps, p.Prime) (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (γ : ℕ × ℕ → ℂ) (t : ℝ) :
    (Ps.card : ℝ) * famG Θ Q k N γ t ≤ Real.log Q / Real.log P * famG Θ Q k N γ t +
      ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t) := by sorry
