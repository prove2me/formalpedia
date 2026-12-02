-- Prove2me | Theorems.hex_69.hex_64.Thm_SparseSDP_TwoSided_lanczosExp_measurable
-- name    : SparseSDP.TwoSided.lanczosExp_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:37:08.575664+00:00
-- url     : https://prove2.me/theorems/69648201-ec7f-55ef-a827-635d26453f16
-- title:
--   Algorithm 4: measurability of the computed Lánczos response
-- statement:
--   For every dimension $d$ and iteration budget $k$, the actual Lánczos exponential program defines a Borel measurable map of the matrix and starting vector:
--
--   $$
--   (K,u)\longmapsto\operatorname{LanczosExp}(K,u,k).
--   $$
--
--   The map includes the early-termination branch when a residual vanishes and the exponential of the resulting tridiagonal matrix. No symmetry, nonzero-vector, or positive-budget assumption is needed for measurability. This establishes the adaptedness prerequisite when Algorithm 7 conditions on a realized Hamiltonian and draws a fresh random direction.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Algorithm 4 and Eq. (85), p. 25; adaptive comparison in Section 7.4, pp. 49–51. Measurability is the implicit prerequisite for conditioning on the computed responses.

import Mathlib
import Definitions.hex_42.hex_5d.Def_SparseSDP_TwoSided_lanczosProg

theorem SparseSDP.TwoSided.lanczosExp_measurable (d k : ℕ) :
    Measurable (fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
      SparseSDP.TwoSided.lanczosExp p.1 p.2 k) := by sorry
