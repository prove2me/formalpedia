-- Prove2me | Theorems.hex_af.hex_76.Thm_IlanSharonWolfson2026_thm514iii_equality
-- name    : IlanSharonWolfson2026.thm514iii_equality
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:20.89502+00:00
-- url     : https://prove2.me/theorems/af76c323-9340-53ce-9ad0-fb4b4ed20368
-- title:
--   Theorem 5.1.4(iii): equality iff uniform on a rotated regular $(t+1)$-gon
-- statement:
--   Let a phase key have $M$ labels with real weights $p_k$ and angles $\alpha_k$, carriers of $g\ge1$ qubits, factors $z_k=e^{ig\alpha_k}$ and moments $\hat\mu(q)=\sum_kp_kz_k^q$; the key hides $t$ copies when $\sigma_t(\varphi)$ does not depend on $\varphi$. If $p_k\ge0$, $\sum_kp_k=1$ and the key hides $t$ copies, then $H(J)=\log_2(t+1)$ if and only if there is a set $S$ of exactly $t+1$ labels with $p_k=1/(t+1)$ on $S$ and $0$ off $S$, and a real $\beta$ with $\{z_k:k\in S\}=\{e^{i(\beta+2\pi j/(t+1))}:0\le j\le t\}$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.4(iii), equality case

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm514iii_equality {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) :
    entropy p = Real.logb 2 (t + 1) ↔
      ∃ S : Finset (Fin M), S.card = t + 1 ∧
        (∀ k, p k = if k ∈ S then 1 / ((t : ℝ) + 1) else 0) ∧
        ∃ β : ℝ, S.image (fun k => Complex.exp (g * α k * Complex.I)) =
          (Finset.range (t + 1)).image
            (fun j : ℕ => Complex.exp (((β + 2 * Real.pi * j / (t + 1) : ℝ) : ℂ) * Complex.I)) := by sorry

end IlanSharonWolfson2026
