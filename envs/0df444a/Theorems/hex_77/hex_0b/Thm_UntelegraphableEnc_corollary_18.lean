-- Prove2me | Theorems.hex_77.hex_0b.Thm_UntelegraphableEnc_corollary_18
-- name    : UntelegraphableEnc.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:13.153373+00:00
-- url     : https://prove2.me/theorems/770bbb01-9fff-5fa6-919e-be9b32db7ee4
-- title:
--   Corollary 18 — two-sided bounds on c²_{t→1}(Q_{r,n}|ℳ) (corrected: lower clause within Lemma 14's range of t)
-- statement:
--   **Corollary 18.** The $t$-copy telegraphing-distinguishing value of the rank-$r$ Haar-measure encryption of $n$ messages is bounded as
--   $$\frac12+\frac16\sqrt{\frac t{\pi r}}+O\Big(\frac{t^{1/2}}{r^{3/2}}\Big)\le c^2_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\le\frac12+\frac{7t}{\sqrt r}.$$
--   Upper clause: for all $r\ge1$, $n\ge2$, $t\in\mathbb N$. Lower clause: there is a constant $C\ge0$ such that for all $r\ge1$, $n\ge2$ and $t\in\mathbb N$ with $\delta_r\le\frac1{2\sqrt{t-1}}$, where $\delta_r=\binom{2r}r/2^{2r+1}$ (written $4\delta_r^2(t-1)\le1$; this is the range of Lemma 14, roughly $t\le\pi r+1$),
--   $$c^2_{t\to1}(\mathcal Q_{r,n}|\mathcal M)\ge\frac12+\frac16\sqrt{\frac t{\pi r}}-C\frac{t^{1/2}}{r^{3/2}}.$$
--
--   Differences from the source:
--   - correction: the lower bound for every $t$ → the lower bound for $t$ with $4\delta_r^2(t-1)\le1$, $\delta_r=\binom{2r}r/2^{2r+1}$; reason: as printed it is false: for any fixed $C$, take $t=r^2$ with $r$ large; then $\frac12+\frac16\sqrt{r/\pi}-C/\sqrt r>1\ge c^2_{t\to1}$ (e.g. $r=50$, $t=5000$ gives $\frac12+\frac16\sqrt{t/(\pi r)}\approx1.44$). The paper derives the clause from Lemma 14, whose hypotheses $t\ge4$, $\delta\le1/(2\sqrt{t-1})$ give the restriction; the cases $t\le3$ (outside Lemma 14) follow from the one-copy bound of Proposition 16 and are kept. Excluded: $t-1>1/(4\delta_r^2)$, which contains the false instances
--   - reading: $O(\cdot)$ / $\Omega(\cdot)$ (never defined in the paper) → one existential constant, quantified before all parameters (uniform in them); an $O(\cdot)$ inside a lower bound is an error term bounded below by $-C$ times its argument; reason: the only reading under which a bound with an error term is non-vacuous and uniform, as the proofs (explicit Stirling bounds) give
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
--   - encoding: $n\in\mathbb N$ → $n\ge2$; reason: a 2-message attack needs two distinct messages; for $n<2$ the value is undefined
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Corollary 18, p. 31

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Corollary 18** (arXiv:2510.00903v1, Corollary 18, p. 31; lower clause corrected). The `t`-copy
telegraphing-distinguishing value of the rank-`r` Haar-measure encryption of `n` messages is bounded
as `1/2 + (1/6)√(t/(πr)) + O(t^{1/2}/r^{3/2}) ≤ c²_{t→1}(Q_{r,n}|ℳ) ≤ 1/2 + 7t/√r`.

Upper clause: all `r ≥ 1`, `n ≥ 2`, `t ∈ ℕ`. Lower clause: one constant `C ≥ 0` uniform in `r`, `n`,
`t`, for `t ∈ ℕ` in the range of Lemma 14, `δ_r ≤ 1/(2√(t−1))` with
`δ_r = C(2r,r)/2^{2r+1}` (written `4δ_r²(t−1) ≤ 1`); without it the printed lower bound exceeds `1`
for `t ≫ r`. -/
theorem corollary_18 :
    (∀ r n t : ℕ, 1 ≤ r → 2 ≤ n →
      cloningValue (haarQECM r n) 2 t 1 measChannels ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r n t : ℕ, 1 ≤ r → 2 ≤ n →
      4 * (((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)) ^ 2 * ((t : ℝ) - 1) ≤ 1 →
      1 / 2 + (1 / 6) * Real.sqrt ((t : ℝ) / (Real.pi * r)) - C * Real.sqrt t / (r : ℝ) ^ (3 / 2 : ℝ) ≤
        cloningValue (haarQECM r n) 2 t 1 measChannels) := by sorry

end UntelegraphableEnc
