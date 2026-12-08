-- Prove2me | Theorems.hex_82.hex_b3.Thm_UntelegraphableEnc_proposition_11
-- name    : UntelegraphableEnc.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:02.911051+00:00
-- url     : https://prove2.me/theorems/82b3d78d-f768-5358-b410-94fa3556df6d
-- title:
--   Proposition 11 — the computational-basis telegraphing attack on the Haar encryption of a bit wins with probability 1/2 + C(2r,r)/2^{2r+1}
-- statement:
--   **Proposition 11.** The winning probability of the attack $\mathcal A$ of §6.1 is
--   $$c_{1\to1}(\mathcal Q_{r,2}|\mathcal A)=\frac12+\frac1{2^{2r+1}}\binom dr,\qquad d=2r ,$$
--   for every $r\ge1$. $\mathcal A=(B,\{P^U_b\},\Phi)$ with $B=H=\mathbb C^{2r}$, $\Phi(\rho)=\sum_i|i\rangle\langle i|\rho|i\rangle\langle i|$, $P^U_b=\sum_{i\in G_{b,U}}|i\rangle\langle i|$, $G_{0,U}=\{i:\langle i|U\sigma_0U^*|i\rangle\ge\langle i|U\sigma_1U^*|i\rangle\}$, $G_{1,U}=[2r]\setminus G_{0,U}$. The statement also records that $\mathcal A$ is a 1-to-1 2-message cloning attack over the measurement channels.
--
--   Differences from the source:
--   - encoding: "the attack $\mathcal A$ above" → an explicit conjunct that $\mathcal A$ is a valid 1-to-1 2-message cloning attack over $\mathcal M$, followed by the value; reason: the paper introduces $\mathcal A$ as a telegraphing attack; the conjunct makes that explicit
--   - encoding: $\binom dr$ → $\binom{2r}r$; reason: $d=2r$ for $\mathcal Q_{r,2}$
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Proposition 11, p. 24

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Proposition 11** (arXiv:2510.00903v1, Proposition 11, p. 24). The winning probability of the
attack `A` above is `c_{1→1}(Q_{r,2}|A) = 1/2 + (1/2^{2r+1}) C(d, r)` (`d = 2r`).

`A` is the telegraphing attack of §6.1 on the rank-`r` Haar encryption of a bit: measure in the
computational basis of `ℂ^{2r}` and guess `b` with `⟨i|Uσ_bU*|i⟩` the larger (ties to `0`). The first
conjunct records that `A` is a 1-to-1 2-message cloning attack over `ℳ`. -/
theorem proposition_11 (r : ℕ) (hr : 1 ≤ r) :
    IsCloningAttack 2 measChannels (pairwiseAttack r 2 0 1) ∧
      cloningProb (pairwiseAttack r 2 0 1) = 1 / 2 + ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1) := by sorry

end UntelegraphableEnc
