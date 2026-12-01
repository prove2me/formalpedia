-- Prove2me | Theorems.hex_5a.hex_86.Thm_ConstRegretMatch_Upper_hstar_post_eq
-- name    : ConstRegretMatch.Upper.hstar_post_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:42:54.607901+00:00
-- url     : https://prove2.me/theorems/5a868a97-5d1c-5472-aeda-99552e3dd5df
-- title:
--   App. B.1, p. 38 — $h^*(q)=h^*(q^+)=\sum_{i\in\mathcal Q_0}\theta_i q^+_i$ for the post-match queue of the resolving step
-- statement:
--   Let $M$ be the matching matrix of a matching network with $n$ agent types and $d$ matches, $r$ the match values, $(z,s)$ a pair defining the redundant matches $\mathcal M_0=\{m: z_m\le 0\}$, the under-demanded types $\mathcal Q_+=\{j: s_j>0\}$ and the over-demanded types $\mathcal Q_0=\{j : s_j\le 0\}$, and let $\theta$ solve the complementary-slackness system of the dual of (SPP): $\theta_j=0$ for $j\in\mathcal Q_+$ and $\sum_i M_{im}\theta_i=r_m$ for $m\notin\mathcal M_0$. Recall
--
--   $$h^*(u)=\min\Big\{\sum_{i\in\mathcal Q_0}\theta_i\,(u-My)_i \;:\; My\le u,\ y\in\mathbb Z^d_{\ge0},\ y_{\mathcal M_0}=0\Big\}.$$
--
--   Let $\mathrm{sel}$ be any tie-breaking selection of maximizers of the integer program (3) $\max\{r\cdot y: My\le q,\ y\in\mathbb Z^d_{\ge 0},\ y_{\mathcal M_0}=0\}$, and for a queue vector $q\in\mathbb Z^n_{\ge0}$ let $q^+$ be the post-match queue of one exhaustive resolving step: $q^+_i=0$ for $i\in\mathcal Q_+$ and $q^+_i=q_i-(M\,\mathrm{sel}(q))_i$ for $i\in\mathcal Q_0$. Then
--
--   $$h^*(q^+)=h^*(q)\qquad\text{and}\qquad h^*(q)=\sum_{i\in\mathcal Q_0}\theta_i\,q^+_i .$$
--
--   Thus $h^*$, the Lyapunov function of the paper's drift analysis, is invariant under the matching step of the exhaustive resolving policy and equals the $\theta$-weighted leftover in the over-demanded queues.
--
--   **Formalization Note** No sign condition on $r$ or $\theta$ and no general-position assumption is needed; the statement holds for every queue vector and every resolving selection.
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023), App. B.1 (Proof of Proposition 4.1), p. 38: "Since q+ is the post-match queue-length vector, no more matches can be performed from q+ itself. Thus, we have h*(q) = h*(q+) = sum_{i in Q0} theta_i q+_i."

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

namespace ConstRegretMatch.Upper

theorem hstar_post_eq {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (z : Fin d → ℝ) (s : Fin n → ℝ) (θ : Fin n → ℝ) (hθ : IsSPPDual N r z s θ)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (hsel : IsResolvingSelection N r (Mzero z) sel)
    (q : Fin n → ℕ) :
    hstar N z s θ (postMatch N sel (Qplus s) q) = hstar N z s θ q ∧
      hstar N z s θ q = ∑ i ∈ Qzero s, θ i * (postMatch N sel (Qplus s) q i : ℝ) := by sorry

end ConstRegretMatch.Upper
