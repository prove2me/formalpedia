-- Prove2me | Theorems.hex_b3.hex_11.Thm_RenyiGapFreeGirth_theorem_2_1
-- name    : RenyiGapFreeGirth.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:49.485951+00:00
-- url     : https://prove2.me/theorems/b3114021-0ae4-5c47-aae6-3be011efa74e
-- title:
--   Theorem 2.1 (Uniform positive-order gaps with explicit finite dimensions): the explicit $\Phi_{r,p_0}$ has $\inf_{p\in[p_0,\infty]}\Delta_p>r/2$
-- statement:
--   For every finite $p_0>0$ and every integer $r\ge1$, the formulas (104), (108) and (124) prescribe a channel of the form (2) — real permutation branch matrices $W_s$ and a real symmetric filter $0\preceq F\preceq I_n$ —
--   $$\Phi_{r,p_0}:M_{2^{N(r,p_0)}}(\mathbb C)\to M_{2^{15r}}(\mathbb C),$$
--   with real algebraic entries, such that $\inf_{p\in[p_0,\infty]}\Delta_p(\Phi_{r,p_0};\Omega_{2^{N(r,p_0)}})>r/2$ (3). The integer $N(r,p_0)$ is given exactly in (113), $N(r,p_0)=8r(72m-7)=36864rh-56r$, and satisfies
--   $$N(r,p_0)\le9216r\,2^{30r}+36864r\Big(45r+20+\frac{r+16}{\min\{p_0,1/2\}}\Big).\qquad(4)$$
--   In particular, for every $g>0$, the choice $r=\lceil2g\rceil$ gives one channel and the same Bell input with a gap greater than $g$ at every order in $[p_0,\infty]$.
--
--   Differences from the source:
--   - encoding: orders p ∈ [p_0, ∞] with ∞ included → p : WithTop ℝ with ⊤ = ∞ and (p_0 : WithTop ℝ) ≤ p; reason: same set of orders; H_∞ = −log of the largest eigenvalue = −log‖ρ‖ for a state
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: inf_{p∈[p_0,∞]} Δ_p(Φ_{r,p_0}; Ω) > r/2 → ∃ c > r/2 with c ≤ Δ_p for every p ∈ [p_0, ∞]; reason: equivalent formulation of a strict lower bound on an infimum
--   - encoding: Φ_{r,p_0} : M_{2^{N(r,p_0)}}(C) → M_{2^{15r}}(C) → input index type legs → V_{3m} with cardinality 2^{N(r,p_0)}; output index type W = S^r with cardinality 2^{15r}; both cardinalities are conclusions; reason: the construction's own bases; no conclusion depends on their order
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: F real symmetric, computed by (124) → F computed as a complex matrix; the channel uses F.map Complex.re; reason: the item asserts that F has zero imaginary part, so both agree
--   - encoding: channel = completely positive trace-preserving linear map → IsLinearMap, positive semidefinite Choi matrix, trace preserving; reason: Choi criterion for complete positivity in finite dimensions
--   - encoding: a channel "with real algebraic entries" → HasRealAlgEntries: every Choi coefficient [Φ(E_ij)]_st has zero imaginary part and real part algebraic over ℚ; reason: these coefficients are the entries of the channel in the fixed matrix-unit bases
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Theorem 2.1, p. 3

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Theorem 2.1 (Uniform positive-order gaps with explicit finite dimensions)**,
arXiv:2610.06533v1, pp. 3-4. For every finite `p₀ > 0` and every integer `r ≥ 1`, the formulas
(104), (108) and (124) prescribe a channel of the form (2) (real permutation branch matrices `W_s`,
real symmetric `0 ⪯ F ⪯ Iₙ`), `Φ_{r,p₀} : M_{2^{N(r,p₀)}}(ℂ) → M_{2^{15r}}(ℂ)`, with real algebraic
entries, such that `inf_{p ∈ [p₀, ∞]} Δ_p(Φ_{r,p₀}; Ω_{2^{N(r,p₀)}}) > r/2` (3). The integer
`N(r, p₀) = 36864rh − 56r` (113) satisfies
`N(r, p₀) ≤ 9216r 2^{30r} + 36864r(45r + 20 + (r + 16)/min{p₀, 1/2})` (4). In particular, for every
`g > 0`, `r = ⌈2g⌉` gives one channel and the same Bell input with a gap greater than `g` at every
order in `[p₀, ∞]`. -/
theorem theorem_2_1 (p0 : ℝ) (hp0 : 0 < p0) :
    (∀ r : ℕ, 1 ≤ r →
      IsChannel (PhiMain p0 r) ∧ HasRealAlgEntries (PhiMain p0 r) ∧
      (∀ s, ∃ σ : Equiv.Perm (InMain (mPar p0 r) r), Wpar p0 r s = σ.permMatrix ℝ) ∧
      (∀ i j, IsRealAlg (Fmain p0 r i j)) ∧
      ((Fmain p0 r).map Complex.re)ᵀ = (Fmain p0 r).map Complex.re ∧
      ((Fmain p0 r).map Complex.re).PosSemidef ∧ (1 - (Fmain p0 r).map Complex.re).PosSemidef ∧
      Fintype.card (InMain (mPar p0 r) r) = 2 ^ Npar p0 r ∧
      Fintype.card (Br 2048 8 r) = 2 ^ (15 * r) ∧
      Npar p0 r = 36864 * r * hPar p0 r - 56 * r ∧
      (∃ c : ℝ, (r : ℝ) / 2 < c ∧
        ∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p → c ≤ gap (PhiMain p0 r) p) ∧
      (Npar p0 r : ℝ) ≤
        9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2))) ∧
    (∀ g : ℝ, 0 < g → ∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p →
      g < gap (PhiMain p0 (rOf g)) p) := by sorry

end RenyiGapFreeGirth
