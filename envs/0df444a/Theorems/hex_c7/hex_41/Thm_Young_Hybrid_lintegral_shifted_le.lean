-- Prove2me | Theorems.hex_c7.hex_41.Thm_Young_Hybrid_lintegral_shifted_le
-- name    : Young.Hybrid.lintegral_shifted_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.427096+00:00
-- url     : https://prove2.me/theorems/c7415b43-ee8d-5beb-8ae1-7ba15f3def5f
-- title:
--   Averaging the shifted weight
-- statement:
--   **Averaging the shifted weight.** Let $G \ge  0$ be continuous with $\int _a^{a+s} G \le  D$ for all $a$, let $0 \le  W \le  B$ be continuous and vanish on $|t| \ge  2T$, and let $0 \le  m(\eta ) \le  \mu  (1+|\eta |)^{-2}$. If $4T \le  s$ and $c \le  s$, then $\int  m(\eta ) \int  W(t - c\eta ) G(t) dt d\eta  \le  64 B \mu  (T/c) D$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Averaging`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Averaging.lean#L136-L242

import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.lintegral_shifted_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : ∀ t, 0 ≤ W t) {B T : ℝ} (hT : 0 < T) (hWB : ∀ t, W t ≤ B)
    (hWs : ∀ t, 2 * T ≤ |t| → W t = 0) {m : ℝ → ℝ} (hm : Measurable m) (hm0 : ∀ η, 0 ≤ m η)
    {μ : ℝ} (hmμ : ∀ η, m η ≤ μ * ((1 + |η|) ^ 2)⁻¹) {c : ℝ} (hc : 0 < c) (hs4 : 4 * T ≤ s)
    (hsc : c ≤ s) :
    ∫⁻ η, ENNReal.ofReal (m η * ∫ t, W (t - c * η) * G t) ≤
      ENNReal.ofReal (64 * B * μ * (T / c) * D) := by sorry
