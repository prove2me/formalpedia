-- Prove2me | Theorems.hex_b2.hex_04.Thm_ConstructiveMOE_corollary_1_2
-- name    : ConstructiveMOE.corollary_1_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:08.700651+00:00
-- url     : https://prove2.me/theorems/b204d50d-4369-5b4f-b63f-040dbbe8e10a
-- title:
--   Corollary 1.2 — the channel $\Phi$ of Theorem 1.1 violates additivity of $H_{p,\min}$ for every $p\in[1,\infty]$ with gap $>3/17179869184$
-- statement:
--   The channel $\Phi$ defined in (1.3), with the parameters of Theorem 1.1, violates additivity of minimum output Rényi-$p$ entropy for all $1\le p\le\infty$, with the uniform lower bound $3/17179869184$ on the gap: for every $p\in[1,\infty]$,
--   $$2H_{p,\min}(\Phi)-H_{p,\min}(\Phi\otimes\Phi)>\frac3{17179869184}.$$
--
--   Differences from the source:
--   - generalization: "violates additivity … with a uniform lower bound $3/17179869184$ on the gap" → the strict inequality $2H_{p,\min}(\Phi)-H_{p,\min}(\Phi\otimes\Phi)>3/17179869184$ for every $p\in[1,\infty]$; reason: the proof ((A.11), (A.18)) gives the strict bound; it implies the gap is at least $3/17179869184>0$, i.e. the source's claim
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
--   - encoding: $H_{\min}$ and $H_{p,\min}$ as a minimum over density matrices → infimum (`⨅`) over all density matrices of the input space (entangled inputs included for the two-use channel); reason: the minimum is attained (compact domain, continuous entropy), and outputs of a channel are density matrices with entropy $\ge 0$, so the infimum is the minimum
--   - encoding: orders $p\in[0,\infty]$ with $H_0,H_1,H_\infty$ defined as limits → `p : ℝ≥0∞` with $H_0=\log\operatorname{rank}$, $H_1=H$ (von Neumann), $H_\infty=-\log\|\cdot\|$ defined explicitly; reason: these are the values of the limits for density matrices; same instances
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Corollary 1.2, p. 2

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_34.hex_27.Def_ConstructiveMOE_Params11

open Matrix
open scoped ENNReal

namespace ConstructiveMOE

/-- **Corollary 1.2**, Shou–Gorshkov, arXiv:2609.23946v2, p. 2. The channel `Φ` of (1.3) with the
parameters of Theorem 1.1 violates additivity of minimum output Rényi-`p` entropy for all
`1 ≤ p ≤ ∞`, with the uniform lower bound `3/17179869184` on the gap:
`2 H_{p,min}(Φ) − H_{p,min}(Φ ⊗ Φ) > 3/17179869184` for every `p ∈ [1, ∞]`. -/
theorem corollary_1_2 :
    ∀ p : ℝ≥0∞, 1 ≤ p →
      2 * Hpmin p Phi11 - Hpmin p (tensorMap Phi11 Phi11) > 3 / 17179869184 := by sorry

end ConstructiveMOE
