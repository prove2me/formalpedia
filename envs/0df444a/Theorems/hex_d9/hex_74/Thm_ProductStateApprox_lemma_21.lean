-- Prove2me | Theorems.hex_d9.hex_74.Thm_ProductStateApprox_lemma_21
-- name    : ProductStateApprox.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:30.320802+00:00
-- url     : https://prove2.me/theorems/d9745c60-9145-5c43-a822-d5bd042e7bc4
-- title:
--   Lemma 21 (Bipartite Self-Decoupling Lemma) (corrected: $(b,\vec c)$ distributed as prefixes of $\nu_w^{\wedge k}$)
-- statement:
--   Let $X_1,\dots,X_m,Y_1,\dots,Y_n,Z$ be jointly distributed finite-valued random variables, $\sigma$ a distribution on a finite set $W$, and for each $w$ in the support of $\sigma$ distributions $\mu_w$ on $[m]$ and $\nu_w$ on $[n]$; let $0<k<\min_{w}|\operatorname{supp}\nu_w|$. With $s=(s_0,\dots,s_{k-1})\sim\nu_w^{\wedge k}$ (Eq. (32)),
--   $$\mathop{\mathbb E}_{0\le k'<k}\mathop{\mathbb E}_{w\sim\sigma}\mathop{\mathbb E}_{a\sim\mu_w}\mathop{\mathbb E}_{s}I(X_a:Y_{s_{k'}}|Y_{s_0}\dots Y_{s_{k'-1}},Z)\le\frac1k\mathop{\mathbb E}_{w\sim\sigma}\mathop{\mathbb E}_{i\sim\mu_w}I\big(X_i:\textstyle\bigcup_{j\in\operatorname{supp}\nu_w}Y_j\big|Z\big),$$
--   that is, $(b,c_1,\dots,c_{k'})$ is distributed as the first $k'+1$ coordinates of $\nu_w^{\wedge k}$. This is what the proof (39)-(41) shows; for $\nu_w$ uniform on its support (the only use, Corollary 22) it is the printed (38).
--
--   Differences from the source:
--   - correction: (b, c1, …, ck′) ∼ ν_w^{∧k′+1} → (b, c1, …, ck′) distributed as the first k′+1 coordinates of ν_w^{∧k} (b = s_{k′}, c = s_0, …, s_{k′−1}); reason: the printed lemma is false for non-uniform ν_w: σ and µ point masses, m = 1, n = 3, k = 2, Y1, Y2 constant, X1 = Y3 a fair bit, Z constant, ν = (0.01, 0.01, 0.98) gives left side 0.5120 nats > right side 0.3466 nats (DISPROOF.md); the relabeling (41) needs the prefix law of ν_w^{∧k} to be ν_w^{∧k′+1}, true only for ν_w uniform on its support
--   - reading: 'jointly distributed random variables', 'another random variable W', 'k < min_w |supp ν_w|' → finite-valued X, Y, Z; W a finite index set with law σ; µ_w, ν_w distributions and k < |supp ν_w| for every w with σ(w) ≠ 0; 0 < k; reason: the minimum is over the support of W, where µ_w, ν_w are defined; k = 0 makes both sides undefined
--   - encoding: X1, …, Xm, Y1, …, Yn, Z → the coordinates inl a, inr (inl b), inr (inr ()) of one joint pmf on Fin m ⊕ Fin n ⊕ Unit (each with its own finite alphabet); reason: the same joint distributions
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 21, p. 20

import Mathlib
import Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 21 (Bipartite Self-Decoupling Lemma), Eq. (38), p. 20, **corrected**. Let
`X_1, …, X_m, Y_1, …, Y_n, Z` be jointly distributed finite-valued random variables (coordinates
`inl a`, `inr (inl b)`, `inr (inr ())` of `p`), `σ` a distribution on a finite set `W`, and for each
`w` in the support of `σ` distributions `µ_w` on `[m]` and `ν_w` on `[n]`, with
`0 < k < min_w |supp ν_w|`. With `s = (s_0, …, s_{k−1}) ∼ ν_w^{∧k}` (Eq. (32)),
`E_{0≤k'<k} E_{w∼σ} E_{a∼µ_w} E_s I(X_a : Y_{s_{k'}} | Y_{s_0} … Y_{s_{k'−1}}, Z)
  ≤ (1/k) E_{w∼σ} E_{i∼µ_w} I(X_i : ∪_{j∈supp ν_w} Y_j | Z)`,
i.e. `(b, c_1, …, c_{k'})` is distributed as the first `k'+1` coordinates of `ν_w^{∧k}`. The printed
version uses `ν_w^{∧k'+1}`; it is false for non-uniform `ν_w` (DISPROOF.md) and coincides with
this one for `ν_w` uniform on its support. -/
theorem lemma_21 {m n : ℕ} {α : Fin m ⊕ Fin n ⊕ Unit → Type} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : (∀ v, α v) → ℝ) (hp : IsPMF p)
    {W : Type} [Fintype W] (σ : W → ℝ) (hσ : IsPMF σ) (μ : W → Fin m → ℝ) (ν : W → Fin n → ℝ)
    (k : ℕ) (hk : 0 < k) (hμ : ∀ w, σ w ≠ 0 → IsPMF (μ w)) (hν : ∀ w, σ w ≠ 0 → IsPMF (ν w))
    (hkν : ∀ w, σ w ≠ 0 → k < suppCard (ν w)) :
    (1 / (k : ℝ)) * ∑ k' : Fin k, ∑ w, σ w * ∑ a, μ w a * ∑ s : Fin k ↪ Fin n, wedge (ν w) k s *
        cCMI p {xSite a} (ySet {s k'})
          (ySet (Finset.univ.image fun l : Fin k'.1 => s ⟨l.1, lt_trans l.2 k'.2⟩) ∪ zSet)
      ≤ (1 / (k : ℝ)) * ∑ w, σ w * ∑ i, μ w i *
          cCMI p {xSite i} (ySet (Finset.univ.filter fun j => ν w j ≠ 0)) zSet := by sorry

end ProductStateApprox
