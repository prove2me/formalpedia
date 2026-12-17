-- Prove2me | Theorems.hex_98.hex_02.Thm_Young_Hybrid_fSep_ptSep
-- name    : Young.Hybrid.fSep_ptSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:06.816826+00:00
-- url     : https://prove2.me/theorems/9802790e-b89a-5cad-9b56-3c8e140f2bb4
-- title:
--   The separated weight at (m1, m2)
-- statement:
--   **The separated weight at $(m_1, m_2)$**: $fSep(ptSep) = v(m_2/M) \psi _s((m_1 - m_2)/V)$, and $\psi _s(y) = ω_0(y) y^{s-1}$ for $y > 0$ ($psiSep_eq_cpow$).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L677-L696

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.fSep_ptSep (v ω₀ : ℝ → ℝ) (s : ℂ) {M V m₁ m₂ : ℝ} (hM : 0 < M) (hV : 0 < V)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    fSep v ω₀ (V / M) s (ptSep M V m₁ m₂) = (v (m₂ / M) : ℂ) * psiSep ω₀ s ((m₁ - m₂) / V) := by sorry
