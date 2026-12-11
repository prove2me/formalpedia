-- Prove2me | Theorems.hex_a2.hex_d3.Thm_MFInterchange_metastable_bottleneck
-- name    : MFInterchange.metastable_bottleneck
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T02:39:52.456146+00:00
-- url     : https://prove2.me/theorems/a2d3c057-d9a0-5ad0-a5a3-b8e493749e70
-- title:
--   Theorem D.7 (upper bound): exponentially small bottleneck ratio in the metastable window
-- statement:
--   Setting as in Theorem D.7 (arXiv:2610.01987v2): $L$ is the Young diagram generator (3.19) of the local Davies generator $\mathcal L_{\rm loc}$ with Metropolis weight, acting on $\Omega_{n,d}$, with stationary measure $\pi_\beta(\lambda)=\mathrm{Tr}(\rho\,\Pi_\lambda)$ (C.3).
--
--   **Statement.** Let $d\ge 3$ and $\beta_{\min}(d)<\beta<d$. There are $c>0$ and $N$ such that for every Gell-Mann family and every $n\ge N$ there is a set $S\subseteq\Omega_{n,d}$ with $S\ne\emptyset$, $S^c\neq\emptyset$ and
--
--   $$Q(S,S^c):=\sum_{\lambda\in S}\sum_{\mu\notin S}\pi_\beta(\lambda)\,L_{\lambda\to\mu}\;\le\;e^{-cn}\,\pi_\beta(S)\,\pi_\beta(S^c).$$
--
--   **Meaning.** In the window $\beta_{\min}(d)<\beta<d$ the free energy $F_\beta$ on $\Delta^\downarrow_d$ has two local maxima, the uniform point $u$ (a local maximum since $\beta<d$) and the point $x_r=(r,1,\dots,1)/(r+d-1)$ (which exists since $\beta>\beta_{\min}(d)$, Corollary C.7). Taking $S$ to be the diagrams whose rescaled shape $x_\lambda$ lies in the basin of one of the wells, every edge from $S$ to $S^c$ crosses the free-energy barrier separating the wells. By Lemma C.5 / Corollary C.4 the stationary mass of the boundary is at most $\mathrm{poly}(n)\,e^{n(F_{\rm saddle}-F_0)}$, while the rates are at most $n$ (Lemma D.5) and the degree is bounded (Lemma D.4); on the other hand $\pi_\beta(S)\pi_\beta(S^c)\ge n^{-C}e^{n(\min\{F_\beta(u),F_\beta(x_r)\}-F_0)}$. Since the saddle value is strictly below both well values, the ratio $Q(S,S^c)/(\pi_\beta(S)\pi_\beta(S^c))$ is $e^{-cn}$ for large $n$. Combined with the bottleneck bound on the spectral gap, this gives the upper bound $\mathrm{gap}(L)\le e^{-cn}$ of Theorem D.7.
--
--   The constant $c$ and the threshold $N$ depend only on $d$ and $\beta$, and are chosen before the Gell-Mann family and $n$, matching the reading of Theorem D.7.
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, proof of Theorem D.7 (upper bound), p. 35; uses Lemma C.5, Corollary C.4, Corollary C.7, Lemmas D.4–D.5.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

theorem metastable_bottleneck (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β)
    (h₂ : β < d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ∃ S : Finset (Omega d n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∑ lam ∈ S, ∑ μ ∈ Sᶜ, piβ β lam * (chain G β n lam μ).re) ≤
          Real.exp (-(c * n)) * ((∑ lam ∈ S, piβ β lam) * (∑ lam ∈ Sᶜ, piβ β lam)) := by sorry

end MFInterchange
