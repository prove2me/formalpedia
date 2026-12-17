-- Prove2me | Theorems.hex_b3.hex_9f.Thm_Young_Hybrid_exists_bound_psiSep
-- name    : Young.Hybrid.exists_bound_psiSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:40.818566+00:00
-- url     : https://prove2.me/theorems/b39fd55f-83b4-5c26-bde8-0d641cb12ec8
-- title:
--   |D^i psi_s(y)| <= C (1 + |s|)^4
-- statement:
--   **$\|D^i \psi _s(y)\| \le  C (1 + |s|)^4$** for $i \le  4$ and $0 \le  Re s \le  2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L284-L403

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.exists_bound_psiSep {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ i ≤ 4, ∀ y,
      ‖iteratedFDeriv ℝ i (psiSep ω₀ s) y‖ ≤ C * (1 + ‖s‖) ^ 4 := by sorry
