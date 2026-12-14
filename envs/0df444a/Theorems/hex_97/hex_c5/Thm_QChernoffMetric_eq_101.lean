-- Prove2me | Theorems.hex_97.hex_c5.Thm_QChernoffMetric_eq_101
-- name    : QChernoffMetric.eq_101
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:00.604582+00:00
-- url     : https://prove2.me/theorems/97c5b2bd-d606-5132-b97b-1842da3280cf
-- title:
--   Eq. (101) — unnormalized quantum Jeffreys prior of single-mode Gaussian states $\sqrt{|\det g|}=\frac1{16\sqrt2}\frac{\tanh(\beta/4)}{\sinh(\beta/2)}\sinh2r$
-- statement:
--   For the metric tensor $g$ of Eq. (100) in the coordinates $(\beta,q,p,r,\phi)$, $\beta>0$: $P_{QC}(\rho)\propto\sqrt{|\det g|}=\frac1{16\sqrt2}\frac{\tanh(\beta/4)}{\sinh(\beta/2)}\sinh2r$ (for $r\ge0$; $|\sinh 2r|$ for all real $r$).
--
--   Differences from the source:
--   - generalization: √|det g| = (1/(16√2)) tanh(β/4) sinh 2r / sinh(β/2), squeezing r ≥ 0 implicit → the same with |sinh 2r|, for every real r; reason: √|det g| ≥ 0, so the printed right side is meant for r ≥ 0, where |sinh 2r| = sinh 2r
--   - encoding: metric tensor g of (100) → gram5 (gaussQCForm β r φ): the Gram matrix (polarization) of the quadratic form (100) in (dβ, dq, dp, dr, dφ); reason: the metric tensor of a line element is its Gram matrix
--   - encoding: squeezing operator S(r, φ) of p. 14 → the φ-sign fixed by Eq. (87) (see eq_91); reason: det g does not depend on φ
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (101), p. 15

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (101)** — the unnormalized quantum Jeffreys prior of single-mode Gaussian states
(arXiv:0708.2343v2, p. 15). For `β > 0` and all `r, φ`, the metric tensor `g` of Eq. (100) in the
coordinates `(β, q, p, r, φ)` satisfies `√|det g| = (1/(16√2)) (tanh(β/4)/sinh(β/2)) |sinh 2r|`
(the printed `sinh 2r` for `r ≥ 0`). -/
theorem eq_101 (β : ℝ) (hβ : 0 < β) (r φ : ℝ) :
    Real.sqrt |(gram5 (gaussQCForm β r φ)).det| =
      1 / (16 * Real.sqrt 2) * (Real.tanh (β / 4) / Real.sinh (β / 2)) * |Real.sinh (2 * r)| := by sorry

end QChernoffMetric
