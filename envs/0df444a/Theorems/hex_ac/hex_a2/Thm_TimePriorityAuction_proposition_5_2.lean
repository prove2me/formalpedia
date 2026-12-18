-- Prove2me | Theorems.hex_ac.hex_a2.Thm_TimePriorityAuction_proposition_5_2
-- name    : TimePriorityAuction.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:16.103486+00:00
-- url     : https://prove2.me/theorems/aca2a1ef-7d45-5138-8dcc-e9e2fed30049
-- title:
--   Proposition 5.2 — extensive margin: for large N, on some range [1, n̄_w) of winner counts effort falls and revenue rises
-- statement:
--   Proposition 5.2 (arXiv:2512.10094v3, p. 18). Suppose that user costs are linear ($Ck$, $C>0$) and contribute to platform revenue. For every $V,\lambda>0$ and time advantage $T>0$ there is $N_0$ such that for every $N\ge N_0$ there is $\bar n_w\in(1,N-1]$ with: for every real winner count $n_w\in[1,\bar n_w)$ (and $n_l=N-n_w$) the type-symmetric equilibrium system of Appendix A.6 has a unique solution $(k_l^*,k_w^*)\in(0,\infty)^2$; along these solutions total effort $n_wk_w^*+n_lk_l^*$ is strictly decreasing and platform revenue $V-Nu_l^*$ strictly increasing in $n_w$; and for every integer $m\in[1,\bar n_w)$ the interior solutions of the system are exactly the interior type-symmetric equilibria of the continuation game with $m$ winners.
--
--   Differences from the source:
--   - reading: 'a range of winner counts' for which 'a unique type-symmetric equilibrium exists' → real n_w ∈ [1, n̄_w), n̄_w > 1, with a unique interior solution of the A.6 first-order system (IsTypeSymFOC); for integer counts in the range these are exactly the interior type-symmetric equilibria (extra conjunct); reason: the text writes the range 'n_w ∈ [1, n̄_w)' (p. 18) and the proof (PDF 44-52) differentiates in α_w = 1 − 1/n_w at n_w = 1; the range need not contain n_w = 2 (planning probe: V = 1, C = 0.01, λT = 0.05, N = 50 has no interior equilibrium at n_w = 2)
--   - reading: 'when the total number of users is large, for any time advantage size' → ∀ T > 0, ∃ N₀, ∀ N ≥ N₀; reason: the proof fixes τ = λT > 0 and ρ = C/V and then lets N → ∞ (PDF 44); a uniform N₀ is not proved
--   - reading: time advantage size, sign not stated → 0 < T; reason: at T = 0 total effort is ((N−1)/N)V/C for every n_w, so 'reduces' fails; the proof fixes τ > 0
--   - reading: 'unique type-symmetric equilibrium' → unique interior solution (k_l, k_w > 0); reason: Section 5 searches for interior equilibria (p. 17) and the proof works on the branch W, L > 0
--   - reading: 'user costs are linear and contribute to platform revenue' → cost C·k with C > 0; platform revenue V − N·u*_l (mwLoserValue); reason: the paper's revenue formula 'sequencer revenue V − N u_l' (PDF 43) and Section 4's R*_A = V − N u*_l (p. 15)
-- source:
--   arXiv:2512.10094v3, Proposition 5.2, p. 18

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff
import Definitions.hex_e0.hex_7f.Def_TimePriorityAuction_IsTypeSymFOC

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 5.2** (arXiv:2512.10094v3, p. 18). With linear costs that contribute to
platform revenue, for any time advantage `T > 0`, when the number of users `N` is large there is
a range `[1, n̄_w)` of winner counts (`n̄_w > 1`) on which the type-symmetric equilibrium system
(winner count `n_w` real, `n_l = N − n_w`) has a unique interior solution
`(k*_l(n_w), k*_w(n_w))`, and on that range total effort `n_w k*_w + n_l k*_l` is strictly
decreasing and platform revenue `V − N u*_l` strictly increasing in `n_w`. For every integer
`m ∈ [1, n̄_w)` the interior solutions of the system are exactly the interior type-symmetric
equilibria of the continuation game with `m` winners. Atoms: (exists), (effort), (revenue). -/
theorem proposition_5_2 (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam)
    (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ nbar : ℝ, 1 < nbar ∧ nbar ≤ (N : ℝ) - 1 ∧ ∃ kl kw : ℝ → ℝ,
        (∀ n ∈ Set.Ico (1 : ℝ) nbar,
          0 < kl n ∧ 0 < kw n ∧ IsTypeSymFOC N V C lam T n (kl n) (kw n) ∧
          ∀ a b : ℝ, 0 < a → 0 < b → IsTypeSymFOC N V C lam T n a b →
            a = kl n ∧ b = kw n) ∧
        StrictAntiOn (fun n => n * kw n + ((N : ℝ) - n) * kl n) (Set.Ico 1 nbar) ∧
        StrictMonoOn (fun n => V - (N : ℝ) * focLoserValue N V C lam T n (kl n) (kw n))
          (Set.Ico 1 nbar) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) < nbar → ∀ a b : ℝ, 0 < a → 0 < b →
          (IsTSNE m (N - m) V C lam T a b ↔ IsTypeSymFOC N V C lam T (m : ℝ) a b)) := by sorry

end TimePriorityAuction
