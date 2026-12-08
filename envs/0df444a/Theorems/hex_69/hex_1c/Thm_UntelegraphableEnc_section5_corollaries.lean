-- Prove2me | Theorems.hex_69.hex_1c.Thm_UntelegraphableEnc_section5_corollaries
-- name    : UntelegraphableEnc.section5_corollaries
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:04.770479+00:00
-- url     : https://prove2.me/theorems/691cc735-6bbb-5b34-8fd6-9af6f4c99624
-- title:
--   Unnumbered corollaries of Section 5 — limit s→∞, t-copy bound, the Q_{r,n} instance and the explicit Q_{r,n} bound (corrected: clause (d) reads 1/N + 7t/√r)
-- statement:
--   **Corollaries of Theorem 10** (p. 23). "From here, it is direct to see that $\lim_{s\to\infty}c^N_{1\to s}(\mathcal Q)=c^N_{1\to1}(\mathcal Q|\mathcal M)$. As a corollary, we also find that if $\|\sigma^k_m\|\le\eta$ for all $k,m$, then $c^N_{t\to s}(\mathcal Q)\le c^N_{t\to1}(\mathcal Q|\mathcal M)+3(\eta d)^t\big(\frac{t\log d}{N^2s}\big)^{1/3}$. For example, in the case of $\mathcal Q=\mathcal Q_{r,n}$ we can take $\eta=\frac1r$, so $c^N_{t\to s}(\mathcal Q_{r,n})\le c^N_{t\to1}(\mathcal Q_{r,n}|\mathcal M)+3n^t\big(\frac{t\log d}{N^2s}\big)^{1/3}\le\frac1N+\frac{14t}{N\sqrt r}+3n^t\big(\frac{t\log d}{N^2s}\big)^{1/3}$."
--
--   Formalized as four clauses, for $1\le N\le|M|$, $s\ge1$ and every $t\in\mathbb N$, $\log=\log_2$, $d=\dim H$:
--
--   (a) for every QECM, $c^N_{1\to s}(\mathcal Q)\to c^N_{1\to1}(\mathcal Q|\mathcal M)$ as $s\to\infty$;
--
--   (b) if $\|\sigma^k_m\|\le\eta$ for all $k,m$, then $c^N_{t\to s}(\mathcal Q)\le c^N_{t\to1}(\mathcal Q|\mathcal M)+3(\eta d)^t\big(\frac{t\log d}{N^2s}\big)^{1/3}$;
--
--   (c) for $\mathcal Q_{r,n}$ ($r\ge1$, $d=rn$): $c^N_{t\to s}(\mathcal Q_{r,n})\le c^N_{t\to1}(\mathcal Q_{r,n}|\mathcal M)+3n^t\big(\frac{t\log d}{N^2s}\big)^{1/3}$;
--
--   (d) for $\mathcal Q_{r,n}$ ($r\ge1$): $c^N_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\le\frac1N+\frac{7t}{\sqrt r}$, which for $N=2$ is the printed $\frac1N+\frac{14t}{N\sqrt r}$ (Theorem 4).
--
--   Differences from the source:
--   - correction: $c^N_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\le\frac1N+\frac{14t}{N\sqrt r}$ for every $N$ → $c^N_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\le\frac1N+\frac{7t}{\sqrt r}$ (identical at $N=2$); reason: the printed bound is false for large $N=n$: at $t=1$, $N=n=10^{60}$, $r=10^{12}$ the §6.3 attack (Proposition 15) wins with probability $\frac1n+\frac{16.4}{n\sqrt r}>\frac1n+\frac{14}{n\sqrt r}$ (its excess grows like $\sqrt{2\ln n}/(n\sqrt r)$; numerical integration, DISPROOF.md); the paper proves the bound only for $N=2$ (Theorem 4), and Theorem 4's argument applied message by message gives $\frac1N+\frac{7t}{\sqrt r}$
--   - encoding: the printed chain with $+3n^t(t\log d/(N^2s))^{1/3}$ on both sides of its last inequality → the equivalent inequality without the common term; reason: subtracting the same real number from both sides
--   - reading: (a) "from here", i.e. under Theorem 10's hypothesis $\eta\ge\int\|\sigma^k_m\|d\pi$ → every QECM; reason: $\eta=1$ always satisfies the hypothesis, since $\|\sigma\|\le1$ for a state
--   - encoding: $N\in\mathbb N$ → $1\le N\le|M|$; reason: an $N$-message attack needs $N$ messages of $M$ and $1/N$ needs $N\ge1$; for other $N$ the value is undefined
--   - encoding: $s\in\mathbb N$ → $s\ge1$; reason: the bounds divide by $N^2s$ and are undefined at $s=0$; only an undefined case is excluded
--   - encoding: $\log$ → $\log_2$ (`Real.logb 2`); reason: Section 2 (p. 7) fixes $\log$ as the binary logarithm
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Unnumbered corollaries of Section 5 (PDF 23), p. 23

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Unnumbered corollaries of Section 5** (arXiv:2510.00903v1, p. 23, after Theorem 10).
"From here, it is direct to see that `lim_{s→∞} c^N_{1→s}(Q) = c^N_{1→1}(Q|ℳ)`. As a corollary, we
also find that if `‖σ^k_m‖ ≤ η` for all `k, m`, then
`c^N_{t→s}(Q) ≤ c^N_{t→1}(Q|ℳ) + 3(ηd)^t (t log d/(N²s))^{1/3}`. For example, in the case of
`Q = Q_{r,n}` we can take `η = 1/r`, so
`c^N_{t→s}(Q_{r,n}) ≤ c^N_{t→1}(Q_{r,n}|ℳ) + 3n^t (t log d/(N²s))^{1/3} ≤ 1/N + 14t/(N√r) + 3n^t (t log d/(N²s))^{1/3}`."

Clauses (a) limit, (b) `t`-copy bound, (c) the `Q_{r,n}` instance (`d = rn`), (d) the final
inequality, corrected to `c^N_{t→1}(Q_{r,n}|ℳ) ≤ 1/N + 7t/√r` (the printed `14t/(N√r)` is false for
large `N = n`; equal to the printed bound at `N = 2`). `log = log₂`, `1 ≤ N ≤ |M|`, `s ≥ 1`, every `t ∈ ℕ`. -/
theorem section5_corollaries :
    (∀ Q : QECM, IsQECM Q → ∀ N : ℕ, 1 ≤ N → N ≤ Fintype.card Q.M →
      Filter.Tendsto (fun s : ℕ => cloningValue Q N 1 s allChannels) Filter.atTop
        (nhds (cloningValue Q N 1 1 measChannels))) ∧
    (∀ (Q : QECM) (η : ℝ), IsQECM Q → (∀ k m, opNorm (Q.σ k m) ≤ η) →
      ∀ N t s : ℕ, 1 ≤ N → N ≤ Fintype.card Q.M → 1 ≤ s →
        cloningValue Q N t s allChannels ≤
          cloningValue Q N t 1 measChannels +
            3 * (η * Fintype.card Q.ι) ^ t *
              ((t : ℝ) * Real.logb 2 (Fintype.card Q.ι) / ((N : ℝ) ^ 2 * s)) ^ (1 / 3 : ℝ)) ∧
    (∀ r n N t s : ℕ, 1 ≤ r → 1 ≤ N → N ≤ n → 1 ≤ s →
      cloningValue (haarQECM r n) N t s allChannels ≤
        cloningValue (haarQECM r n) N t 1 measChannels +
          3 * (n : ℝ) ^ t * ((t : ℝ) * Real.logb 2 ((r * n : ℕ) : ℝ) / ((N : ℝ) ^ 2 * s)) ^ (1 / 3 : ℝ)) ∧
    (∀ r n N t : ℕ, 1 ≤ r → 1 ≤ N → N ≤ n →
      cloningValue (haarQECM r n) N t 1 measChannels ≤ 1 / (N : ℝ) + 7 * (t : ℝ) / Real.sqrt r) := by sorry

end UntelegraphableEnc
