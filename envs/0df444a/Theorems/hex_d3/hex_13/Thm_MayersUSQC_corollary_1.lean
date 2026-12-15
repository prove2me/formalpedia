-- Prove2me | Theorems.hex_d3.hex_13.Thm_MayersUSQC_corollary_1
-- name    : MayersUSQC.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:09.952431+00:00
-- url     : https://prove2.me/theorems/d3137c88-9a2e-5be9-b749-8040527f5651
-- title:
--   Corollary 1 — a view with the strong small sphere property of radius $d''\le d_W/2$ has $p(k|v)=2^{-m}$
-- statement:
--   In the modified protocol, for every attack of Eve–Bob and every view $v$ with $p(v)>0$: if $v$ has the strong small sphere property with radius $d''$ (the operator $E_{q|c}$ annihilates $\Psi_{\bar E}\otimes\Psi(\alpha,\tilde b[E])$ for every $\alpha$ with $d(\alpha,h[E])\ge d''$) and $d''\le d_W/2$ for the code $F$ and privacy matrix $K$ of the view, then $v$ is $0$-informative about the key: $p(k|v)=2^{-m}$ for every $k\in\{0,1\}^m$, $k=K\bullet g[E]$.
--
--   Differences from the source:
--   - reading: p(k|v) = 2^{−m} for every k → the same for every view with p(v) > 0; reason: p(k|v) is undefined when p(v) = 0
--   - generalization: E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}| of rank one, without loss of generality (p. 377) → E_{(h,j)|c} any positive operators with h-marginal E_{h|b̃}; the sphere properties are stated through E_{q|c} and reduce to Eq. (25) and Definition 5 for φ̃_{c,q} in the rank-one case; reason: it covers every attack of the paper and needs no refinement argument
--   - reading: G* = C^⊥[F, K] − C^⊥[F], "the linear combinations of rows in F and K which contain at least one row in K" (p. 360) → G* = {uF + wK | w ≠ 0}; it equals the set difference when the rows of K are independent modulo those of F and contains 0 otherwise; reason: p. 360 remarks that d_W > 0 implies the rows of K are linearly independent, which holds only under this reading; the proof of Lemma 4 bounds exactly this event. Under the set-difference reading Corollary 1 is false (DISPROOF.md)
--   - generalization: r and m depend on d_T; F and K are determined in view of n_E, r and m (pp. 368–370) → F, r and m are arbitrary functions (a CodeRule) of the public data (a, b, R, g[R], 𝒟, h[R]) available before Step 5; reason: every rule of the paper is such a function; the statement holds for all of them
--   - reading: p_T, the test probability → 0 ≤ p_T ≤ 1; reason: p_T is a probability; Corollary 1 does not use p_T > 0
--   - encoding: any realization of the BB84 states (Fig. 1: 0°, 90°, 45°, −45°) → |0⟩, |1⟩, (|0⟩ ± |1⟩)/√2; reason: the paper says the proof is the same for any realization; this is the one of Fig. 1
--   - reading: quantum systems H^A, H^B, H^E (Section 3.3 works with a finite orthonormal basis) → finite-dimensional spaces ℂ^bS, ℂ^e and finite outcome sets J; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Corollary 1, p. 382

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Corollary 1 (p. 382): in the modified protocol, if
the view `v` has the strong small sphere property with a radius `d″ ≤ d_W/2`, then `v` is
`0`-informative about every `k`, that is, `p(k|v) = 2^{−m}` for every `k ∈ {0,1}^m` (for a view of
positive probability, where `p(k|v)` is defined). Here `k = K • g[E]`, `m` is its length, and
`d_W` is the minimal weight of `G*` for the code `F` and the privacy matrix `K` of the view. The
statement holds for every Eve–Bob attack (POVM elements of any rank). -/
theorem corollary_1 (N : ℕ) (P : Params) (hpT : 0 ≤ P.pT) (hpT1 : P.pT ≤ 1) (rule : CodeRule N)
    {J : Type} [Fintype J] (A : EveBobAttack N rule J) (v : ModView N rule J) (d : ℝ)
    (hv : 0 < probView (modLaw P rule A) v) (hssp : ViewStrongSmallSphere rule A v d)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * d)) (k : Bits (modLen rule v)) :
    condKey (modLaw P rule A) ⟨v, k⟩ = ((2 : ℝ) ^ modLen rule v)⁻¹ := by sorry

end MayersUSQC
