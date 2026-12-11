-- Prove2me | Theorems.hex_74.hex_ae.Thm_Ilic2026_Gskm_formula
-- name    : Ilic2026.Gskm_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:43.645612+00:00
-- url     : https://prove2.me/theorems/74ae786c-d8ae-502c-bd26-fd376dc74cd1
-- title:
--   Closed formula for $R(G_{s,k,m})$
-- statement:
--   For all $s,k,m$: $R(G_{s,k,m})=\frac{t(t-1)}{2a}+\frac{tm}{\sqrt{ab}}+\frac{sm(m-1)}{2b}+\frac{sm}{\sqrt b}$ with $t=sk$, $a=t-1+m$ (natural subtraction), $b=m+k$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Proposition 3.3 and Remark 3.4(b) ("the same computation")

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem Gskm_formula (s k m : ℕ) :
    randic (Gskm s k m) =
      (s * k : ℝ) * ((s * k - 1 : ℕ) : ℝ) / (2 * ((s * k - 1 + m : ℕ) : ℝ))
      + (s * k * m : ℝ) / Real.sqrt (((s * k - 1 + m : ℕ) : ℝ) * (m + k))
      + (s * m : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * (m + k))
      + (s * m : ℝ) / Real.sqrt (m + k) := by sorry

end Ilic2026
