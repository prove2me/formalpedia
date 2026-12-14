-- Prove2me | Theorems.hex_73.hex_cf.Thm_FasterRandDD_proposition_S2
-- name    : FasterRandDD.proposition_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:32.57037+00:00
-- url     : https://prove2.me/theorems/73cf139b-98c8-554f-8629-021326586466
-- title:
--   Proposition S2 — time-reversal symmetry and S(T) = 0 give ∫₀ᵀ V(t)S(t) dt = 0
-- statement:
--   Let $V$ be an integrable function on $[0,T]$ ($T\ge0$) with values bounded operators on a complex Hilbert space, $S(t)=\int_0^tV$. If $S(T)=0$ and $V(t)=V(T-t)$ for all $t\in[0,T]$, then $\int_0^TV(t)S(t)\,dt=0$ (S50).
--
--   Differences from the source:
--   - encoding: V(t) an operator-valued function (integrals assumed to exist) → V : ℝ → bounded operators on a complex Hilbert space, interval-integrable on [0,T], 0 ≤ T; reason: integrability only excludes cases where the paper's integrals are undefined
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Proposition S2, SM p. 7 (PDF p. 14)

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution

open MeasureTheory

/-!
Proposition S2 — Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*,
arXiv:2409.18369v2, SM p. 7, Eq. (S50) (PDF p. 14).

`V` is an integrable operator-valued function on `[0, T]` (bounded operators on a complex Hilbert
space) with `S(T) = 0` and the time-reversal symmetry `V(t) = V(T - t)` on `[0, T]`.
-/

namespace FasterRandDD

theorem proposition_S2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (V : ℝ → H →L[ℂ] H) (T : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hST : ria V T = 0)
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) T, V t = V (T - t)) :
    ∫ t in (0 : ℝ)..T, V t * ria V t = 0 := by sorry
