-- Prove2me | Theorems.hex_7f.hex_5d.Thm_Kyprianou_Ch10_Levy_levyMeasure_of_parameters
-- name    : Kyprianou.Ch10.Levy.levyMeasure_of_parameters
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:48:23.716359+00:00
-- url     : https://prove2.me/theorems/7f5d5898-aa7c-52e4-9b5b-0ce53b9a0f83
-- title:
--   Embedded jump measure is a Levy measure
-- statement:
--   Let $T$ be a branching mechanism parameter set in the sense of Kyprianou Chapter 10, with jump measure $\mu$ on $[0,\infty)$ satisfying $\mu(\{0\}) = 0$ and $\int \min(1, z^2)\,\mu(dz) < \infty$. Let $\nu$ be the pushforward of $\mu$ along the inclusion $[0,\infty) \hookrightarrow \mathbb{R}$. Then $\nu$ is a L\u00e9vy measure on $\mathbb{R}$ in the sense of $\mathrm{IsLevyMeasure}$, i.e. $\nu(\{0\}) = 0$ and $\int \min(1, x^2)\,\nu(dx) < \infty$, and $\nu$ gives no mass to the negative half-line, $\nu((-\infty, 0)) = 0$.
--
--   This is the measure-embedding step that lets a Chapter 10 mechanism be fed into the L\u00e9vy--Khintchine existence theorem: the jump data of the mechanism is exactly a L\u00e9vy measure supported on $[0,\infty)$.
--
--   **Formalization Note** The jump measure lives on $\mathbb{R}_{\ge 0}$ and is pushed forward along the coercion to $\mathbb{R}$; the integrability condition is transported with `lintegral_map`.
-- source:
--   Kyprianou (2006), Chapter 10 branching mechanisms; Ch10 Build 5 scope (SCOPE.md section 2, Block A, lemma A1). Parameters from Def_Kyprianou_Ch10_Core01; IsLevyMeasure from Def_LeanLevy_Levy_LevyMeasure.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Levy.levyMeasure_of_parameters
    (T : Kyprianou.Ch10.Mechanism.Parameters) :
    ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)) ∧
      (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0 := by sorry
