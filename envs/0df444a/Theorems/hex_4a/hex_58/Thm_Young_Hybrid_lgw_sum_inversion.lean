-- Prove2me | Theorems.hex_4a.hex_58.Thm_Young_Hybrid_lgw_sum_inversion
-- name    : Young.Hybrid.lgw_sum_inversion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:31.702249+00:00
-- url     : https://prove2.me/theorems/4a58205d-c185-5860-988b-daa5d93b7461
-- title:
--   Mellin inversion for series
-- statement:
--   **Mellin inversion for series**: if $Σ |a_i| m_i^{-\sigma } < \infty $ (all $m_i > 0$) and $X > 0$, then $Σ a_i w(m_i/X) = (1/2\pi ) \int  w̃(\sigma  + it) X^{\sigma  + it} Σ a_i m_i^{-(\sigma  + it)} dt$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L121-L164

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.lgw_sum_inversion {ι : Type*} [Countable ι] (a : ι → ℂ) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    {X σ : ℝ} (hX : 0 < X) (hs : Summable fun i ↦ ‖a i‖ * m i ^ (-σ)) :
    ∑' i, a i * lgw (m i / X) = 1 / (2 * Real.pi) *
      ∫ t : ℝ, gwM (σ + t * I) * (X : ℂ) ^ (σ + t * I) *
        ∑' i, a i * (m i : ℂ) ^ (-(σ + t * I)) := by sorry
