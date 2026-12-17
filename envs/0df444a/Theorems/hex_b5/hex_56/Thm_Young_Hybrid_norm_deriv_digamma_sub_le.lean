-- Prove2me | Theorems.hex_b5.hex_56.Thm_Young_Hybrid_norm_deriv_digamma_sub_le
-- name    : Young.Hybrid.norm_deriv_digamma_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:10.967318+00:00
-- url     : https://prove2.me/theorems/b556bb80-5da9-589c-9b4b-6b3fd5371098
-- title:
--   |psi'(b) - psi'(a)| <= (|b - a| + 2C)/m^2 when |a|, |b| >= m
-- statement:
--   $|\psi '(b) - \psi '(a)| \le  (|b - a| + 2C)/m^2$ when $|a|, |b| \ge  m$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L63-L91

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_deriv_digamma_sub_le {δ m : ℝ} (hδ : 0 < δ) (hm0 : 0 < m) {a b : ℂ}
    (ha : δ ≤ a.re) (hb : δ ≤ b.re) (hma : m ≤ ‖a‖) (hmb : m ≤ ‖b‖) :
    ‖deriv Complex.digamma b - deriv Complex.digamma a‖ ≤ (‖b - a‖ + 2 * digC δ) / m ^ 2 := by sorry
