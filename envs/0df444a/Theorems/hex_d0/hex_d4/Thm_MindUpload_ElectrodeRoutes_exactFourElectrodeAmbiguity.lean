-- Prove2me | Theorems.hex_d0.hex_d4.Thm_MindUpload_ElectrodeRoutes_exactFourElectrodeAmbiguity
-- name    : MindUpload.ElectrodeRoutes.exactFourElectrodeAmbiguity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:35:18.531725+00:00
-- url     : https://prove2.me/theorems/d0d45ade-0ef5-54c6-aff3-81238384fe1d
-- title:
--   Sharp ambiguity of a voltage difference with two redundant routes and one faulty reading
-- statement:
--   HumanFlux motivates recording how each EEG channel was referenced. Consider a synthetic, simultaneous calibration with four real potentials $x_0,x_1,x_2,x_3$ in common units. The same labeled report provides five signed differences, corresponding to
--   $$
--   x_0-x_1,quad x_0-x_2,quad x_2-x_1,quad x_0-x_3,quad x_3-x_1.
--   $$
--   For a known tolerance $\varepsilon\ge0$, a candidate set of potentials is compatible with the report if all but at most one reading differ from their corresponding true differences by at most $\varepsilon$. The exceptional reading may be arbitrary, and two candidates need not label the same reading exceptional.
--
--   Prove that the smallest uniform upper bound on the absolute difference between the two candidates' values of $x_0-x_1$, over all reports and all compatible candidate pairs, is $4\varepsilon$. Concentrate on ambiguity in a single simultaneous calibration, not on identifying the faulty channel or on asserting that the error assumptions describe actual EEG recordings.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MindUpload.ElectrodeRoutes

def edge (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![x 0-x 1, x 0-x 2, x 2-x 1, x 0-x 3, x 3-x 1]

def compatible (e : ℝ) (r : Fin 5 → ℝ) (x : Fin 4 → ℝ) : Prop :=
  ∃ j : Fin 5, ∀ i : Fin 5, i ≠ j → |edge x i - r i| ≤ e

theorem exactFourElectrodeAmbiguity (e B : ℝ) (he : 0 ≤ e) :
    (∀ (r : Fin 5 → ℝ) (x y : Fin 4 → ℝ),
      compatible e r x → compatible e r y →
      |(x 0-x 1)-(y 0-y 1)| ≤ B) ↔ 4*e ≤ B := by sorry

end MindUpload.ElectrodeRoutes
