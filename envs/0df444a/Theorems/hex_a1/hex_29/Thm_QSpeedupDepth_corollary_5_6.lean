-- Prove2me | Theorems.hex_a1.hex_29.Thm_QSpeedupDepth_corollary_5_6
-- name    : QSpeedupDepth.corollary_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:40.357209+00:00
-- url     : https://prove2.me/theorems/a1294faa-576f-5719-965d-b5032cd47fd8
-- title:
--   Corollary 5.6 (p. 18): hybrid-method consequences — round-1 weights are input-independent, distinguishing tests force Σ√dist ≥ Ω(√γ), final distinguishability
-- statement:
--   There is an absolute $c>0$ such that for every $t$-parallel $d$-round algorithm:
--   (i) $w_i^{(1)}(x)=w_i^{(1)}(y)$ and $w_S^{(1)}(x)=w_S^{(1)}(y)$ for all $i,S,x,y$;
--   (ii) for $x\neq y$, $r\in[d]$, a threshold $\gamma$ and a test $\phi$ on subsets with $\mathbb E_{D_x^{(r)}}[\phi]\ge\gamma$ and $\mathbb E_{D_y^{(r)}}[\phi]\le\gamma/2$: $\sum_{r'\in[r-1]}\sqrt{\mathrm{dist}_{w^{(r')}(x)}(x,y)}\ge\sum_{r'\in[r-1]}\sqrt{\mathrm{dist}_{D_x^{(r')}}(x,y)}\ge c\sqrt\gamma$;
--   (iii) for $x\ne y$: $\big(2\sum_{r\in[d]}\sqrt{\mathrm{dist}_{w^{(r)}(x)}(x,y)}\big)^2\ge\big(2\sum_{r\in[d]}\sqrt{\mathrm{dist}_{D_x^{(r)}}(x,y)}\big)^2\ge(\sqrt{f(x)}-\sqrt{f(y)})^2$.
--   The 'in particular $\phi(S)=1[i\in S]$' sentence of (ii) is an instance.
--
--   Differences from the source:
--   - reading: Ω(√γ) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: a binary test ϕ : {S} → {0,1}, E_{D}[ϕ] → a predicate φ on Finset (Fin N), prS D φ; reason: same tests
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Corollary 5.6, p. 18

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Corollary 5.6** (arXiv:2608.19158v1, p. 18). For a `d`-round `t`-parallel algorithm:
(i) `w_i^{(1)}(x) = w_i^{(1)}(y)` and `w_S^{(1)}(x) = w_S^{(1)}(y)`; (ii) for `x ≠ y`, `r ∈ [d]` and a
test `ϕ` with `E_{D_x^{(r)}}[ϕ] ≥ γ` and `E_{D_y^{(r)}}[ϕ] ≤ γ/2`,
`Σ_{r'<r} √dist_{w^{(r')}(x)}(x,y) ≥ Σ_{r'<r} √dist_{D_x^{(r')}}(x,y) ≥ c √γ`; (iii) for `x ≠ y`,
`(2 Σ_r √dist_{w^{(r)}(x)}(x,y))² ≥ (2 Σ_r √dist_{D_x^{(r)}}(x,y))² ≥ (√f(x) − √f(y))²`. -/
theorem corollary_5_6 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d),
    ((∀ (i : Fin N) (x y : Cube N), A.w i 1 x = A.w i 1 y) ∧
      ∀ (S : Finset (Fin N)) (x y : Cube N), A.wSet S 1 x = A.wSet S 1 y) ∧
    (∀ x y : Cube N, x ≠ y → ∀ r : ℕ, 1 ≤ r → r ≤ d → ∀ (γ : ℝ) (φ : Finset (Fin N) → Prop),
      γ ≤ prS (A.Dx r x) φ → prS (A.Dx r y) φ ≤ γ / 2 →
        ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distD (A.Dx r' x) x y) ≤
          ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distW (A.wvec r' x) x y) ∧
        c * Real.sqrt γ ≤ ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distD (A.Dx r' x) x y)) ∧
    (∀ x y : Cube N, x ≠ y →
      (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y)) ^ 2 ≤
          (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distW (A.wvec r x) x y)) ^ 2 ∧
        (Real.sqrt (A.acc x) - Real.sqrt (A.acc y)) ^ 2 ≤
          (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y)) ^ 2) := by sorry

end QSpeedupDepth
