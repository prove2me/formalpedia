-- Prove2me | Theorems.hex_89.hex_bc.Thm_QCEquivAnd_claim_4_2
-- name    : QCEquivAnd.claim_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:11.210492+00:00
-- url     : https://prove2.me/theorems/89bc5439-4fab-5e65-8443-4cab771dba85
-- title:
--   Claim 4.2 — Fourier tail of $\mathbb E_{x_{M(\rho)}}[g|_\rho]$ under $\rho\sim U_p$
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}$, let $D$ be a semi-adaptive max-degree restriction tree of depth $d$ for $f$ with lifted restrictions $D\circ\mathrm{And}_2$, let $p\in(0,1)$ with $pd$ an integer, and let $g:\{0,1\}^n\to\{0,1\}$ be any Boolean function of the $x$-variables. Then for every integer $k\ge0$,
--   $$\mathbb E_{\rho\sim U_p(D\circ\mathrm{And}_2)}\Bigl[\bigl\|\widehat{\mathbb E_{x_{M(\rho)}}[g|_\rho]}\bigr\|_1^{\ge k}\Bigr]\ \le\ \sum_{t=k}^{pd}\Bigl(p\sqrt{\tfrac{ed}{t}}\Bigr)^t,$$
--   and if $k\ge 4ep^2d$ this expectation is at most $2^{-k+1}$.
--
--   Random lifted restrictions with masking kill the high-level Fourier mass of every Boolean function of $x$; this is what makes low-degree approximations survive the restriction in the proof of Theorem 1.3.
--
--   Differences from the source:
--   - reading: deg(Q|ρ) when Q|ρ is the zero polynomial (max of an empty set) → deg(0) = 0 (`MLPoly.deg` is the supremum in ℕ); reason: Example 3.5 (p. 10) states deg(Or_n|ρ) = |ρ⁻¹(∗)| = 0 for the all-zero ρ ∈ D, where Or_n|ρ = 0, so the paper reads the degree of the zero polynomial as 0
--   - encoding: p ∈ (0,1) with pd an integer → real p with 0 < p < 1 and a natural number m with m = p·d; reason: the same parameters
--   - reading: the summand (p√(ed/t))^t at t = 0 (present only when k = 0) → 1; reason: the proof bounds the t-th level by √C(d,t)·p^t, which is 1 at t = 0
--   - encoding: E over U_p(D∘And2), Fourier mass of a function of the free x-variables → uniform average over U, Fourier coefficients on the 2n-cube; reason: Fourier coefficients of a function that ignores some coordinates are the same on either cube
--   - encoding: Definition 3.2's max-degree restriction of a nonzero polynomial → IsMaxDegree for every Q, so f ≡ 0 is admitted; reason: for f ≡ 0 the paper's notion is undefined; in Lean a max-degree tree for 0 has depth 0 (every leaf has no star), an extra degenerate case outside the paper's definition; no instance with f ≢ 0 changes
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 14, Claim 4.2

import Mathlib
import Definitions.hex_61.hex_dd.Def_QCEquivAnd_Lift
import Definitions.hex_4d.hex_99.Def_QCEquivAnd_Fourier

namespace QCEquivAnd

/-- Claim 4.2 (arXiv:2606.03249v1, p. 14): let `D` be a semi-adaptive max-degree restriction tree
of depth `d` for `f`, `D ∘ And2` its lifted restrictions, `p ∈ (0,1)` with `pd = m` an integer,
and `g` any Boolean function of the `x`-variables. For every integer `k ≥ 0`,
`𝔼_{ρ∼U_p(D∘And2)} ‖(𝔼_{x_{M(ρ)}}[g|ρ])^‖₁^{≥k} ≤ Σ_{t=k}^{pd} (p √(ed/t))^t`, and if
`k ≥ 4 e p² d` this expectation is at most `2^{−k+1}`. -/
theorem claim_4_2 {n d : ℕ} (f : Cube (Fin n) → Bool) (D : Finset (Restriction (Fin n)))
    (hD : IsSemiAdaptiveTree d D) (hmax : IsMaxDegTree (toPoly (boolFn f)) D)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : (m : ℝ) = p * d)
    (g : Cube (Fin n) → Bool) (k : ℕ) :
    upExpect D m (fun ρ => l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k)
        ≤ ∑ t ∈ Finset.Icc k m, claim42Term p d t ∧
    (4 * Real.exp 1 * p ^ 2 * d ≤ k →
      upExpect D m (fun ρ => l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k)
        ≤ (2 : ℝ) ^ ((1 : ℤ) - k)) := by sorry

end QCEquivAnd
