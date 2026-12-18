-- Prove2me | Theorems.hex_cb.hex_77.Thm_CalibMechDesign_prefixOccupationLearning
-- name    : CalibMechDesign.prefixOccupationLearning
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:55:02.009485+00:00
-- url     : https://prove2.me/theorems/cb776bb9-648d-5a29-8a57-90c0e378eb0c
-- title:
--   A prefix posterior approximately factors later occupation measures
-- statement:
--   Let $P_n$ be a consistent sequence of joint laws of a finite state and a public type-allocation history. For every $\delta>0$ there is a horizon $k$ with prefix posteriors $q_h$ such that for every $T\ge k$ and each occupation coordinate $(s,t,a)$,
--   $$\sum_h |X_h^T(s,t,a)-q_h(s)\sum_j X_h^T(j,t,a)|\le\delta.$$
--   Here $X_h^T$ is occupation restricted to paths extending $h$. The estimate holds simultaneously for all future horizons.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, necessity of Theorem 4, posterior comparison (C.25)–(C.26), pp. 49–51. Finite-prefix analogue for bounded occupation tests.

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
import Theorems.hex_4e.hex_06.Thm_CalibMechDesign_finitePosteriorEnergy
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical

theorem CalibMechDesign.prefixOccupationLearning {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Belief Ω) (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hpre : ∀ k n (e : k ≤ n) s (h : Word Θ A k),
      ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ (k : ℕ) (q : Word Θ A k → Belief Ω), (∀ h s, (∑ j, P k j h) * (q h).val s = P k s h) ∧
      ∀ T, k ≤ T → ∀ s t a,
        ∑ h, |marked P h T s t a - (q h).val s * ∑ j, marked P h T j t a| ≤ δ := by sorry
