-- Prove2me | Theorems.hex_c6.hex_b7.Thm_UntelegraphableEnc_theorem_4
-- name    : UntelegraphableEnc.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:05.732795+00:00
-- url     : https://prove2.me/theorems/c6b7277d-5ff4-5446-8821-2fbefce8a090
-- title:
--   Theorem 4 — t-copy untelegraphable-indistinguishable security of Q_{r,n}: c²_{t→1}(Q_{r,n}|ℳ) ≤ 1/2 + 7t/√r, strong
-- statement:
--   **Theorem 4.** The rank-$r$ Haar-measure encryption of $n$ messages achieves strong untelegraphable-indistinguishable security, with $t$-copy telegraphing-distinguishing value upper bounded as
--   $$c^2_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\le\frac12+\frac{7t}{\sqrt r}.$$
--   Precisely: (i) for all $r\ge1$, $n\ge2$ and $t\in\mathbb N$, the supremum of the cloning probability over all $t$-to-$1$ $2$-message cloning attacks over the measurement channels (any two distinct messages, measurement channels on $(\mathbb C^{rn})^{\otimes t}$ of any finite output dimension, POVMs measurable in the key) is at most $\frac12+\frac{7t}{\sqrt r}$; (ii) for every fixed $n\ge2$ and $t\in\mathbb N$, along $r=2^\lambda$ there is a negligible $\eta$ with $c^2_{t\to1}(\mathcal Q_{2^\lambda,n}|\mathcal M)\le\frac12+\eta(\lambda)$ for every $\lambda$. No relation between $t$, $r$ and $d=rn$ is assumed.
--
--   Differences from the source:
--   - reading: "achieves strong untelegraphable-indistinguishable security" (Definition 4 defines "strong" only for efficient families $\{\mathcal Q_\lambda\}$) → there is a negligible $\eta$ with value $\le\frac12+\eta(\lambda)$ for every $\lambda$, along $r=2^\lambda$ with $n\ge2$ and $t$ fixed; reason: the Haar scheme is not efficient (Remark 1); this is the security-parameter family the bound is about, and it is implied by the explicit bound
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
--   - encoding: $n\in\mathbb N$ → $n\ge2$; reason: a 2-message attack needs two distinct messages; for $n<2$ the value is undefined
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 4, p. 15

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 4** (Broadbent–Culf–Rochette, arXiv:2510.00903v1, Theorem 4, p. 15). The rank-`r`
Haar-measure encryption of `n` messages achieves strong untelegraphable-indistinguishable security,
with `t`-copy telegraphing-distinguishing value upper bounded as
`c²_{t→1}(Q_{r,n}|ℳ) ≤ 1/2 + 7t/√r`.

First conjunct: for all `r ≥ 1`, `n ≥ 2`, `t ∈ ℕ` (at `t = 0` the value is `1/2`), the supremum over all `t`-to-`1` `2`-message
cloning attacks over the measurement channels `ℳ` (receivers of every finite dimension, POVMs
measurable in the key) is at most `1/2 + 7t/√r`. Second conjunct ("strong" security, reading of
Definition 4): for every fixed `n ≥ 2` and `t`, along `r = 2^λ` the scheme is
`η(λ)`-untelegraphable-indistinguishable secure for a negligible `η`. -/
theorem theorem_4 :
    (∀ r n t : ℕ, 1 ≤ r → 2 ≤ n →
      cloningValue (haarQECM r n) 2 t 1 measChannels ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r) ∧
    (∀ n t : ℕ, 2 ≤ n → ∃ η : ℕ → ℝ, Negligible η ∧
      ∀ l : ℕ, cloningValue (haarQECM (2 ^ l) n) 2 t 1 measChannels ≤ 1 / 2 + η l) := by sorry

end UntelegraphableEnc
