-- Prove2me | Theorems.hex_b8.hex_fc.Thm_UntelegraphableEnc_corollary_17
-- name    : UntelegraphableEnc.corollary_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:13.345255+00:00
-- url     : https://prove2.me/theorems/b8fc1bc5-c238-53a4-b458-95969d870192
-- title:
--   Corollary 17 — c_{1→1}(Q_{r,n}|ℳ) ≥ 1/n + 1/(n√(πr)) + O(1/(n r^{3/2}))
-- statement:
--   **Corollary 17.** The telegraphing value of the rank-$r$ Haar-measure encryption of $n$ messages is lower-bounded as
--   $$c_{1\to1}(\mathcal Q_{r,n}|\mathcal M)\ge\frac1n+\frac1{n\sqrt{\pi r}}+O\Big(\frac1{nr^{3/2}}\Big):$$
--   there is a constant $C\ge0$ such that $c_{1\to1}(\mathcal Q_{r,n}|\mathcal M)\ge\frac1n+\frac1{n\sqrt{\pi r}}-\frac C{nr^{3/2}}$ for all $r\ge1$ and $n\ge2$ (the $n$-message telegraphing value).
--
--   Differences from the source:
--   - reading: $O(\cdot)$ / $\Omega(\cdot)$ (never defined in the paper) → one existential constant, quantified before all parameters (uniform in them); an $O(\cdot)$ inside a lower bound is an error term bounded below by $-C$ times its argument; reason: the only reading under which a bound with an error term is non-vacuous and uniform, as the proofs (explicit Stirling bounds) give
--   - encoding: $n\in\mathbb N$ → $n\ge2$; reason: the bound uses two distinct messages ([BL20, Thm 12] argument); for $n=1$ the value is $1$
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Corollary 17, p. 31

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Corollary 17** (arXiv:2510.00903v1, Corollary 17, p. 31). The telegraphing value of the
rank-`r` Haar-measure encryption of `n` messages is lower-bounded as
`c_{1→1}(Q_{r,n}|ℳ) ≥ 1/n + 1/(n√(πr)) + O(1/(n r^{3/2}))`.

The `O(·)` error term is bounded below by `−C/(n r^{3/2})` for one constant `C ≥ 0` uniform in
`r ≥ 1` and `n ≥ 2`. -/
theorem corollary_17 : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n : ℕ, 1 ≤ r → 2 ≤ n →
    1 / (n : ℝ) + 1 / (n * Real.sqrt (Real.pi * r)) - C / (n * (r : ℝ) ^ (3 / 2 : ℝ)) ≤
      cloningValue (haarQECM r n) n 1 1 measChannels := by sorry

end UntelegraphableEnc
