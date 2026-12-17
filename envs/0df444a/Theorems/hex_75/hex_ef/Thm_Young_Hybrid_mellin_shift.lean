-- Prove2me | Theorems.hex_75.hex_ef.Thm_Young_Hybrid_mellin_shift
-- name    : Young.Hybrid.mellin_shift
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:13.188569+00:00
-- url     : https://prove2.me/theorems/75efea0a-2ecb-53e2-bca5-0324bfff7d64
-- title:
--   The Mellin step of Proposition 5.3
-- statement:
--   **The Mellin step of Proposition 5.3.** If $Z(s) = Σ a_n n^{-s}$ on $Re s = 2$, and $Z = E/(s - 1) + F$ on $Re s > 0$ with $E$, $F$ holomorphic there and $Z \ll  1 + |Im s|$ on $\varepsilon  \le  Re s \le  2$, $|Im s| \ge  1$, then $Σ a_n w(n/X) = w̃(1) X E(1) + (1/2\pi ) \int  w̃(\varepsilon  + iy) X^{\varepsilon +iy} Z(\varepsilon  + iy) dy$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MellinShift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MellinShift.lean#L345-L458

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

theorem Young.Hybrid.mellin_shift (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {a : ℕ → ℂ} {Z E F : ℂ → ℂ}
    (hsum : ∀ y : ℝ, HasSum (fun n ↦ a n * (n : ℂ) ^ (-((2 : ℝ) + y * I))) (Z ((2 : ℝ) + y * I)))
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ))
    (hZ : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = (s - 1)⁻¹ * E s + F s)
    (hE : DifferentiableOn ℂ E {s | 0 < s.re}) (hF : DifferentiableOn ℂ F {s | 0 < s.re})
    (hbound : ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|)) :
    HasSum (fun n ↦ a n * w.w (n / X))
      (mellinW w 1 * X * E 1 + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * Z (ε + y * I)) := by sorry
