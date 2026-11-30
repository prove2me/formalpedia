-- Prove2me | Theorems.hex_78.hex_a1.Thm_DerivativeChainPrivate_horodisk_lens_drop_telescope
-- name    : DerivativeChainPrivate.horodisk_lens_drop_telescope
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-28T16:49:36.689619+00:00
-- url     : https://prove2.me/theorems/78a1f09c-1e18-4931-bba1-b4fb0f5e531e
-- title:
--   Single-Sign Horodisk Aggregate Lens-Drop Telescope
-- statement:
--   Let $n \ge 1$, $\sigma \in \{-1, +1\}$, and let $r, \phi : \{0, \dots, n - 1\} \to \mathbb{R}$ represent horodisk coordinates along an $r$-nondecreasing chain with $0 \le r_i \le 1$, $r_0 \ge \frac{1}{2}$, $-\frac{\pi}{2} \le \phi_i \le \frac{\pi}{2}$, and $\sigma\phi_0 \ge 0$. Set $\Psi_{\pm}(i) := 2 r_i(\frac{\pi}{2} \pm \phi_i)$ and $\Psi_{\sigma}(i) := 2 r_i(\frac{\pi}{2} + \sigma\phi_i)$. If the step lengths $d_i$ satisfy $d_i \le \max(\Psi_+(i + 1) - \Psi_+(i),\, \Psi_-(i + 1) - \Psi_-(i))$ for all $0 \le i < n - 1$, then
--
--   $$
--   \sum_{i=0}^{n-2} d_i \;\le\; \frac{5\pi}{2} + 2 \sum_{i=0}^{n-2} \max\bigl(0,\; \Psi_{\sigma}(i) - \Psi_{\sigma}(i + 1)\bigr).
--   $$
--
--   This inequality reduces the total Euclidean length of any horodisk-monotone derivative chain to the aggregate lens-drop sum of a single signed potential $\Psi_{\sigma}$, showing in particular that any $0$-switch horodisk chain has length at most $\frac{5\pi}{2} R$.
-- source:
--   Derivative-Chain Research Delivery (2026-11-20), direct_q1_q2_synthesis_and_new_theorems.md, Section 4, Proposition 3.1.

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.horodisk_lens_drop_telescope {n : ℕ} (hn : 1 ≤ n)
    (r φ : Fin n → ℝ) (d : Fin (n - 1) → ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hr_lo : ∀ i, 0 ≤ r i) (hr_hi : ∀ i, r i ≤ 1)
    (hr0 : (1 : ℝ) / 2 ≤ r ⟨0, by omega⟩)
    (hr_mono : ∀ i : Fin (n - 1), r ⟨i.val, by omega⟩ ≤ r ⟨i.val + 1, by omega⟩)
    (hφ_lo : ∀ i, -(Real.pi / 2) ≤ φ i) (hφ_hi : ∀ i, φ i ≤ Real.pi / 2)
    (hφ0 : 0 ≤ σ * φ ⟨0, by omega⟩)
    (hstep : ∀ i : Fin (n - 1),
      d i ≤ max
        (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 + φ ⟨i.val + 1, by omega⟩) -
         2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 + φ ⟨i.val, by omega⟩))
        (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 - φ ⟨i.val + 1, by omega⟩) -
         2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 - φ ⟨i.val, by omega⟩))) :
    ∑ i : Fin (n - 1), d i ≤
      5 * Real.pi / 2 +
      2 * ∑ i : Fin (n - 1),
        max 0
          (2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 + σ * φ ⟨i.val, by omega⟩) -
           2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 + σ * φ ⟨i.val + 1, by omega⟩)) := by sorry
