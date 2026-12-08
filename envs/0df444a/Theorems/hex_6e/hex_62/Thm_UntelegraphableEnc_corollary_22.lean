-- Prove2me | Theorems.hex_6e.hex_62.Thm_UntelegraphableEnc_corollary_22
-- name    : UntelegraphableEnc.corollary_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:05.802477+00:00
-- url     : https://prove2.me/theorems/6e62f126-2885-5fe3-9f3b-4f38c3f4f9b3
-- title:
--   Corollary 22 — lower bounds on telegraphing and cloning values of every correct QECM, and c²_{1→2}(Q) = 1/2 + Ω(1/√d) (corrected: N ≥ 2)
-- statement:
--   **Corollary 22.** Let $\mathcal Q=(M,K,\mu,H,\{\sigma^k_m\})$ be a correct QECM. Then, writing $d=\dim H$ and $r=d-|M|+1$,
--   $$c^N_{1\to1}(\mathcal Q|\mathcal M)\ge\frac1N+\frac1{N\sqrt{\pi r}}+O\Big(\frac1{Nr^{3/2}}\Big),\qquad c^N_{1\to2}(\mathcal Q)\ge\frac1N+\frac1{N\sqrt{\pi r}}+O\Big(\frac1{Nr^{3/2}}\Big),$$
--   $$c^N_{t\to t+1}(\mathcal Q)\ge\frac1N+\frac1{57N^2\sqrt{\pi t^3r}}+O\Big(\frac1{N^2(tr)^{3/2}}\Big).$$
--   In particular, previous work has shown $c^2_{1\to2}(\mathcal Q)=\frac12+\Omega(1/d)$ [MST21], which is strengthened to $c^2_{1\to2}(\mathcal Q)=\frac12+\Omega(1/\sqrt d)$.
--
--   Formalized: there is one constant $C\ge0$ such that the three bounds hold, with each $O(\cdot)$ replaced by $-C$ times its argument, for every correct QECM $\mathcal Q$, every $2\le N\le|M|$ and every $t\ge1$; and there is one constant $c>0$ such that $c^2_{1\to2}(\mathcal Q)\ge\frac12+\frac c{\sqrt d}$ for every correct QECM with $|M|\ge2$.
--
--   Differences from the source:
--   - correction: $N$ unrestricted → $2\le N\le|M|$; reason: for $N=1$ every value is $1$ while the right sides exceed $1$ for large $r$ (e.g. $\frac1N+\frac1{N\sqrt{\pi r}}-\frac C{Nr^{3/2}}>1$); the paper's route ([BL20, Thm 12], Corollary 17) uses two distinct messages
--   - reading: $O(\cdot)$ / $\Omega(\cdot)$ (never defined in the paper) → one existential constant, quantified before all parameters (uniform in them); an $O(\cdot)$ inside a lower bound is an error term bounded below by $-C$ times its argument; reason: the only reading under which a bound with an error term is non-vacuous and uniform, as the proofs (explicit Stirling bounds) give
--   - reading: "$c^2_{1\to2}(\mathcal Q)=\frac12+\Omega(1/\sqrt d)$" → the lower bound $c^2_{1\to2}(\mathcal Q)\ge\frac12+\frac c{\sqrt d}$ for every correct $\mathcal Q$ with $|M|\ge2$; reason: $\Omega$ is a lower bound; a 2-message value needs two messages
--   - encoding: $r=\dim H-|M|+1$ → the natural number $\dim H+1-|M|$; reason: correctness forces $|M|\le\dim H$, so no truncation occurs
--   - encoding: $t\in\mathbb N$ → $t\ge1$; reason: the printed third bound $\frac1{57N^2\sqrt{\pi t^3r}}$ is undefined at $t=0$; only an undefined case is excluded
--   - reading: correctness: $\int_K\operatorname{Tr}(P^k_m\sigma^k_m)\,d\pi(k)\ge1-\varepsilon$ → the same, with the integrand required to be integrable; reason: so that the integral is the Lebesgue integral the paper writes; a non-integrable integrand gives no meaningful bound
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Corollary 22, p. 35

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Corollary 22** (arXiv:2510.00903v1, Corollary 22, p. 35). Let `Q = (M, K, µ, H, {σ^k_m})` be a
correct QECM. Then, writing `d = dim H` and `r = d − |M| + 1`,
`c^N_{1→1}(Q|ℳ) ≥ 1/N + 1/(N√(πr)) + O(1/(N r^{3/2}))`,
`c^N_{1→2}(Q) ≥ 1/N + 1/(N√(πr)) + O(1/(N r^{3/2}))`,
`c^N_{t→t+1}(Q) ≥ 1/N + 1/(57N²√(πt³r)) + O(1/(N²(tr)^{3/2}))`,
and in particular `c²_{1→2}(Q) = 1/2 + Ω(1/√d)`.

Each `O(·)` is one constant `C ≥ 0` uniform in `Q`, `N` and `t`; the `Ω(·)` is one constant
`c > 0` uniform in `Q`. The bounds are stated for `2 ≤ N ≤ |M|` (corrected: at `N = 1` the value is
`1`) and `t ≥ 1`. -/
theorem corollary_22 :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ Q : QECM, IsQECM Q → IsCorrect Q → ∀ N t : ℕ,
      2 ≤ N → N ≤ Fintype.card Q.M → 1 ≤ t →
      let r : ℝ := ((Fintype.card Q.ι + 1 - Fintype.card Q.M : ℕ) : ℝ)
      1 / (N : ℝ) + 1 / (N * Real.sqrt (Real.pi * r)) - C / (N * r ^ (3 / 2 : ℝ)) ≤
          cloningValue Q N 1 1 measChannels ∧
        1 / (N : ℝ) + 1 / (N * Real.sqrt (Real.pi * r)) - C / (N * r ^ (3 / 2 : ℝ)) ≤
          cloningValue Q N 1 2 allChannels ∧
        1 / (N : ℝ) + 1 / (57 * (N : ℝ) ^ 2 * Real.sqrt (Real.pi * (t : ℝ) ^ 3 * r)) -
            C / ((N : ℝ) ^ 2 * ((t : ℝ) * r) ^ (3 / 2 : ℝ)) ≤
          cloningValue Q N t (t + 1) allChannels) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ Q : QECM, IsQECM Q → IsCorrect Q → 2 ≤ Fintype.card Q.M →
      1 / 2 + c / Real.sqrt (Fintype.card Q.ι) ≤ cloningValue Q 2 1 2 allChannels) := by sorry

end UntelegraphableEnc
