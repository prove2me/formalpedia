-- Prove2me | Theorems.hex_a3.hex_7f.Thm_ManjiJung2026RS_lemma_4
-- name    : ManjiJung2026RS.lemma_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:13.439909+00:00
-- url     : https://prove2.me/theorems/a37febe3-a1b5-53c9-b34b-fde66218f928
-- title:
--   Lemma 4: the branch 2 phase is increasing from 0 to 3π/4
-- statement:
--   β_2(θ) = arg(e^{iθ} - (2cos θ - √(2cos 2θ))) is strictly increasing on (0, π/4], tends to 0 as θ tends to 0 from above, and equals 3π/4 at π/4.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Lemma 4

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem lemma_4 :
    StrictMonoOn (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ))) (Set.Ioc 0 (Real.pi / 4)) ∧
    Filter.Tendsto (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Complex.arg (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      ((2 * Real.cos (Real.pi / 4) - Real.sqrt (2 * Real.cos (2 * (Real.pi / 4))) : ℝ) : ℂ)) =
      3 * Real.pi / 4 := by
  sorry

end ManjiJung2026RS
