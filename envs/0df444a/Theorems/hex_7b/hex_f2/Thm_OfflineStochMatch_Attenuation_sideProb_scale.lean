-- Prove2me | Theorems.hex_7b.hex_f2.Thm_OfflineStochMatch_Attenuation_sideProb_scale
-- name    : OfflineStochMatch.Attenuation.sideProb_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:18:06.312024+00:00
-- url     : https://prove2.me/theorems/7bf2214e-03f5-5dd4-a773-1b9e424b73f7
-- title:
--   Scaling the LP solution down slows the side probability: $S_{Zy}(u)\le S_y(Zu)$
-- statement:
--   Fix an edge $e$, an endpoint $r$ of $e$, and let $E(r)$ be the edges other than $e$ incident to $r$. For an LP vector $y\in[0,1]^E$ and probabilities $p\in[0,1]^E$, let $S_y(x)$ denote the one-sided relaxed probability at $r$ (definition `sideProb`): every $f\in E(r)$ independently arrives before $e$ with probability $x$, is selected with probability $y_f$, survives attenuation with probability $\tilde a(p_f y_f)$, and succeeds with probability $p_f$; $S_y(x)$ is the probability that no edge of $E(r)$ succeeds and fewer than $t_r$ edges fail. Here $\tilde a$ is the exponential attenuation $\tilde a(z)=e^{-z/2}$ or the linear attenuation $\tilde a(z)=1-z/2$.
--
--   For every $Z\in[0,1]$ and $u\in[0,1]$,
--
--   $$S_{Zy}(u)\;\le\;S_y(Zu),$$
--
--   where $Zy$ is the LP vector $f\mapsto Z y_f$.
--
--   In $S_{Zy}(u)$, edge $f$ succeeds with probability $uZy_f\tilde a(p_fZy_f)p_f$ and fails with probability $uZy_f\tilde a(p_fZy_f)(1-p_f)$; in $S_y(Zu)$ the same quantities carry $\tilde a(p_fy_f)\le\tilde a(p_fZy_f)$. Since the probability of the event decreases when any edge's success or failure probability increases, the inequality follows. Combined with the substitution $x=Zu$, it reduces the cumulative bound $\int_0^Z$ for the vector $y$ to a bound on $\int_0^1$ for the vector $Zy$.
--
--   **Formalization Note** The attenuation hypothesis is the disjunction `aT = expAtt (1/2) ∨ aT = linAtt (1/2)`; only $0\le\tilde a\le1$ on $[0,1]$ and monotonicity of $\tilde a$ are used.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11-15 (one-sided relaxed condition at an endpoint r of e, the attenuated probing of the edges of E(r), and the bound (9) on its probability)

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem sideProb_scale {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (Z u : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sideProb G p t (fun f => Z * y f) aT e r u ≤ sideProb G p t y aT e r (Z * u) := by sorry

end OfflineStochMatch.Attenuation
