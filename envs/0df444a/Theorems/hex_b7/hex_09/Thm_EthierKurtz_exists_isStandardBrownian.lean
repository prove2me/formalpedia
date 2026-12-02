-- Prove2me | Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
-- name    : EthierKurtz.exists_isStandardBrownian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:02:32.335182+00:00
-- url     : https://prove2.me/theorems/b709d4af-b9fb-5851-b35b-db793922f52d
-- title:
--   Existence of a standard $d$-dimensional Brownian motion
-- statement:
--   For every dimension $d\ge 0$ there is a probability space $(\Omega,\mathcal F,\mathbb P)$ carrying a standard $d$-dimensional Brownian motion $W=(W_t)_{t\ge 0}$, $W_t:\Omega\to\mathbb R^d$, in the following sense:
--
--   1. every $W_t$ is measurable;
--   2. every path $t\mapsto W_t(\omega)$ is continuous on $[0,\infty)$;
--   3. each coordinate process $(W^i_t)_{t\ge0}$ is a real Brownian motion: its finite-dimensional laws are centred Gaussian with covariance $\mathbb E[W^i_sW^i_t]=s\wedge t$, and its paths are almost surely continuous;
--   4. the coordinate processes $W^1,\dots,W^d$ are mutually independent.
--
--   This is Wiener's existence theorem for Brownian motion, in the $d$-dimensional form used throughout the mission paper: the limiting diffusion (1.1) is driven by a standard $d$-dimensional Brownian motion $B$. Any statement that quantifies over all probability spaces carrying such a motion (for instance the transition function of (1.1)) needs this result to be non-vacuous.
--
--   **Formalization Note** The predicate is `EthierKurtz.IsStandardBrownian`, which uses Mathlib's `IsBrownianReal` for the coordinates and requires continuity of every path. The sample space $\Omega$ lives in `Type` (the lowest universe).
-- source:
--   Mörters–Peres, Brownian Motion (Cambridge Univ. Press, 2010), Ch. 1, Theorem 1.3 (Wiener: standard Brownian motion exists) and the definition of d-dimensional Brownian motion as d independent coordinates (Ch. 1); used in Jin–Pang–Xu–Xu, arXiv:2209.07361v1, p. 2, (1.1).

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EthierKurtz

theorem exists_isStandardBrownian (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ W : ℝ≥0 → Ω → SDEState d, IsStandardBrownian P W := by sorry

end EthierKurtz
