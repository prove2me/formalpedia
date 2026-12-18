-- Prove2me | Theorems.hex_64.hex_89.Thm_QMAQCMASpecForr_claim_7_6
-- name    : QMAQCMASpecForr.claim_7_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:32.057086+00:00
-- url     : https://prove2.me/theorems/6489a8d2-f877-5236-a192-757a5a9ff99e
-- title:
--   Claim 7.6 (corrected: Strong includes y = 0^n) (proof of Lemma 7.3) (p. 34): entrywise concentration of M^{S,U}
-- statement:
--   For every multiset $S$, $\kappa\in[0,1]$ and $\rho\ge0$: $\mathbb P_U\big[\max_{x,x'\in S}|M^S_{x,x'}-M^{S,U}_{x,x'}|>\rho\big]\le2\ell^2e^{-\rho^22^n/2}$, where $U$ is drawn given $S$ as in $\mathsf{Strong}_\kappa$, $M^{S,U}$ is $H^{\otimes n}\Pi_UH^{\otimes n}$ on $S$ and $M^S=\mathbb E_U[M^{S,U}]$.
--
--   Differences from the source:
--   - reading: Claim 7.6 inside the proof of Lemma 7.3 → the lemma's parameters kappa in [0,1] and rho >= 0 as hypotheses; reason: the claim is stated in the proof of Lemma 7.3 for its kappa, rho
--   - encoding: max_{x,x'} |…| > rho → some x, x' in S with |…| > rho; reason: the same event
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Claim 7.6 (proof of Lemma 7.3), p. 34

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 7.6** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 34). For every multiset `S`,
`ℙ_U[max_{x,x' ∈ S} |M^S_{x,x'} − M^{S,U}_{x,x'}| > ρ] ≤ 2ℓ² e^{−ρ² 2^n / 2}`, with `U` drawn
given `S` as in `Strong_κ`. -/
theorem claim_7_6 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (s : Fin ℓ → Cube n) :
    uProb κ s (fun U => ∃ x ∈ elems s, ∃ x' ∈ elems s, ρ < ‖MSfull κ s x x' - HUH U x x'‖) ≤
      2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by sorry

end QMAQCMASpecForr
