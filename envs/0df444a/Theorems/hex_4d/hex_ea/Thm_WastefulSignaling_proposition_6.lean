-- Prove2me | Theorems.hex_4d.hex_ea.Thm_WastefulSignaling_proposition_6
-- name    : WastefulSignaling.proposition_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:29.100592+00:00
-- url     : https://prove2.me/theorems/4dea520a-d681-5f18-93ac-376f4512b7d3
-- title:
--   Aggregate dissipation: N·E[C(A^{m,N}(θ),θ)] → s·m
-- statement:
--   With $N$ symmetric agents $(D,S,s,F)$ (Section 5 assumptions, density $f$) and $m\ge1$ fixed prizes, for any separating equilibria $A_N$ of the common game ($N>m$): $\lim_{N\to\infty}N\int_0^1C(A_N(\theta),\theta)f(\theta)\,d\theta=s\cdot m$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - reading: the common separating-equilibrium strategy A^{m,N} of N symmetric agents → a separating equilibrium of agent 1's induced game with benefit s·P_{{2..N},m}, all opponents with CDF F; reason: with symmetric agents every agent's game is the same (pp. 15–16, 25)
--   - encoding: E[C(A^{m,N}(θ),θ)] with θ ∼ F → ∫₀¹ C(A(θ),θ) f(θ) dθ; reason: F has density f on [0,1]
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 6, p. 26 (PDF p. 27)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament

open Set Filter Topology
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 6** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 6, p. 26 (PDF p. 27)). Consider the signaling tournament with `m` prizes and `N`
symmetric agents, and let `A^{m,N}` denote the common separating-equilibrium strategy. Holding
`m` fixed as `N → ∞`, expected aggregate signaling costs converge to the full value of the prizes:
`lim_{N→∞} N · E[C(A^{m,N}(θ), θ)] = s · m`.

**Formalization Note.** Symmetric agents share `(D, S, s, F)` with density `f`
(`IsTournamentAgent`); every agent's opponents are the other `N − 1` agents, all with CDF `F`,
so the common game is agent 1's, with benefit `s · P_{{2..N}, m}`. `A N` is any separating
equilibrium of that game for each `N > m` (`m ≥ 1` fixed). The expectation over `θ ∼ F` is
`∫₀¹ C(A(θ), θ) f(θ) dθ`. -/
theorem proposition_6 (D : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (s : ℝ) (F f : ℝ → ℝ)
    (hag : IsTournamentAgent D S s F f) (m : ℕ) (hm : 1 ≤ m) (A : ℕ → ℝ → ℝ)
    (hA : ∀ N, m < N →
      IsSeparatingEqPure 1 (tournamentBenefit s (fun _ => F) N m 1) (mulCost D S) (A N)) :
    Tendsto (fun N : ℕ => (N : ℝ) * ∫ θ in (0 : ℝ)..1, (mulCost D S (A N θ) θ).toReal * f θ)
      atTop (𝓝 (s * m)) := by sorry

end WastefulSignaling
