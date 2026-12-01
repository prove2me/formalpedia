-- Prove2me | Theorems.hex_63.hex_1f.Thm_ConstRegretMatch_Upper_hstar_epoch_increment
-- name    : ConstRegretMatch.Upper.hstar_epoch_increment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:02:49.442807+00:00
-- url     : https://prove2.me/theorems/631fcdac-f30d-5391-8e2c-c992ef75b246
-- title:
--   p. 41 — under exhaustive resolving, $h^*$ of the epoch queue changes by at most $O(\tau)$ per epoch
-- statement:
--   Consider the exhaustive resolving policy with inter-action delay $\tau$ on a matching network with matching matrix $M$ and match values $r>0$, run along an arbitrary arrival path from the empty market, and let $Q^{t_k}$ be its pre-match queue at the decision epoch $t_k=k\tau$. Let $\theta\ge0$ be a dual vector of (SPP), i.e. $\theta_j=0$ on the under-demanded types $\mathcal Q_+$ and $\sum_iM_{im}\theta_i=r_m$ on the active matches, and let $\Theta\ge\max_i\theta_i$ and $R\ge\max(0,\max_m r_m)$. Then for every $k\ge0$,
--
--   $$h^*\big(Q^{t_{k+1}}\big)\le h^*\big(Q^{t_k}\big)+\Theta\,\tau
--   \qquad\text{and}\qquad
--   h^*\big(Q^{t_k}\big)\le h^*\big(Q^{t_{k+1}}\big)+R\,\tau ,$$
--
--   where $h^*(u)=\min\{\sum_{i\in\mathcal Q_0}\theta_i(u-My)_i: My\le u,\ y\in\mathbb Z^d_{\ge0},\ y_{\mathcal M_0}=0\}$ is the function (7).
--
--   So the Lyapunov function $h^*$ of the epoch chain has increments bounded by a constant multiple of $\tau$: it can grow at most by the $\theta$-weight of the $\tau$ new arrivals, and it can drop at most by the value of the matches performed, of which there are at most $\tau$. This is the deterministic content of Lemma B.2 used in the paper to pass from a linear to an exponential Lyapunov function.
--
--   **Formalization Note** The redundant matches and the two classes of types are given by an arbitrary pair $(z,s)$; no general-position assumption is needed. The bounds hold pathwise, for every arrival path and every tie-breaking selection.
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023), App. B.1, p. 41: Lemma B.2 and the display C = sup_q E_q[exp |h*(Q^tau) - h*(q)|] <= exp(bar theta n tau), i.e. |h*(Q^tau) - h*(q)| = O(tau) for one epoch of the exhaustive resolving policy.

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

namespace ConstRegretMatch.Upper

/-- App. B.1, p. 41: under the exhaustive resolving policy `h*` of the epoch queue changes by at most
a constant times `τ` from one decision epoch to the next: it grows by at most `Θτ` (`Θ ≥ θ_i`) and
drops by at most `R τ` (`R ≥ r_m`). -/
theorem hstar_epoch_increment {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) (z : Fin d → ℝ) (s : Fin n → ℝ) (θ : Fin n → ℝ)
    (hθ : IsSPPDual N r z s θ) (hθ0 : ∀ i, 0 ≤ θ i) (Θ : ℝ) (hΘ : ∀ i, θ i ≤ Θ)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ m, r m ≤ R)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (hsel : IsResolvingSelection N r (Mzero z) sel)
    (τ k : ℕ) (ω : ℕ → Fin n) :
    hstar N z s θ (epochQueue N sel (Qplus s) τ (k + 1) ω) ≤
        hstar N z s θ (epochQueue N sel (Qplus s) τ k ω) + Θ * τ ∧
      hstar N z s θ (epochQueue N sel (Qplus s) τ k ω) ≤
        hstar N z s θ (epochQueue N sel (Qplus s) τ (k + 1) ω) + R * τ := by sorry

end ConstRegretMatch.Upper
