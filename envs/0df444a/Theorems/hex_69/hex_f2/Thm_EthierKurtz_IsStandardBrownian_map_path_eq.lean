-- Prove2me | Theorems.hex_69.hex_f2.Thm_EthierKurtz_IsStandardBrownian_map_path_eq
-- name    : EthierKurtz.IsStandardBrownian.map_path_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:29.487584+00:00
-- url     : https://prove2.me/theorems/69f2872d-5bf6-50c9-ac9d-03245e34a8bb
-- title:
--   The path law of a standard $d$-dimensional Brownian motion is unique
-- statement:
--   Let $W=(W_t)_{t\ge0}$ on a probability space $(\Omega,\mathcal F,P)$ and $W'=(W'_t)_{t\ge0}$ on a probability space $(\Omega',\mathcal F',P')$ be standard $d$-dimensional Brownian motions in the sense of `EthierKurtz.IsStandardBrownian` (measurable evaluations, continuous paths, independent coordinates that are real Brownian motions). Then their laws on the path space $(\mathbb R^d)^{[0,\infty)}$, equipped with the product $\sigma$-algebra, coincide:
--
--   $$P\circ (W_\cdot)^{-1}=P'\circ (W'_\cdot)^{-1}.$$
--
--   Consequently, the expectation of any measurable functional of the path (for instance of an Euler scheme driven by the path) does not depend on which Brownian motion drives it. In the multilevel Langevin analysis this is what allows the Markov property of the Euler scheme to be expressed with the original Brownian motion after a time shift.
--
--   **Formalization Note.** Both measures are characterized as the projective limit of the finite-dimensional laws, which are products over the $d$ coordinates of Mathlib's Gaussian projective family.
-- source:
--   Uniqueness of the law of Brownian motion (finite-dimensional distributions determine the law on the product σ-algebra). Used in Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, p. 24, proof of Lemma 3.2 (Markov property step, eq. (36)).

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EthierKurtz

theorem IsStandardBrownian.map_path_eq {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (W : ℝ≥0 → Ω → SDEState d) (W' : ℝ≥0 → Ω' → SDEState d)
    (hW : IsStandardBrownian P W) (hW' : IsStandardBrownian P' W') :
    P.map (fun ω t => W t ω) = P'.map (fun ω t => W' t ω) := by sorry

end EthierKurtz
