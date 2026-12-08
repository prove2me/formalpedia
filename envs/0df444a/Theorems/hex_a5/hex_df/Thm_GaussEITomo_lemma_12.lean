-- Prove2me | Theorems.hex_a5.hex_df.Thm_GaussEITomo_lemma_12
-- name    : GaussEITomo.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:01.690917+00:00
-- url     : https://prove2.me/theorems/a5dfe1ca-947a-5c25-a6f3-5d55c0e2af99
-- title:
--   Lemma 12 — one adaptive unsqueezing step: $\|V_{\rm new}^{-1}\|_\infty\le\sqrt{1+\frac{2\zeta}{1-\zeta}(\|V^{-1}\|_\infty+1)}$; $\zeta\le1/4$ case; $N>N_h(n,\delta)$ gives $\zeta\le1/4$, $N_h=O(n)$
-- statement:
--   1. (S108) Let $V$ be a valid covariance matrix and $\hat V$ an estimate as in Theorem 10, i.e. $0\le\hat V-V\le\frac{2\zeta}{1-\zeta}(V+\mathbb 1)$ (S97) for some $\zeta\in(0,1)$, with a Williamson decomposition $\hat V=\hat S\hat D\hat S^{\mathsf T}$. Then $V_{\rm new}=\hat S^{-1}V\hat S^{-\mathsf T}$ satisfies $\|V_{\rm new}^{-1}\|_\infty\le\sqrt{1+\frac{2\zeta}{1-\zeta}(\|V^{-1}\|_\infty+1)}$.
--   2. If $\hat V$ is the Theorem 10 estimate from $N\ge1$ heterodyne samples of $\rho(V,m)$ ($n\ge1$, $\delta\in(0,1)$) and $\zeta\le1/4$, then with probability at least $1-\delta$, $\|V_{\rm new}^{-1}\|_\infty\le\sqrt{5/3+(2/3)\|V^{-1}\|_\infty}$ for every Williamson decomposition of $\hat V$.
--   3. $N>N_h(n,\delta)=80(\sqrt{2n}+\sqrt{2\log(2/\delta)})^2$ guarantees $\zeta\le1/4$, and $N_h(n,\delta)=O(n)$: for each $\delta\in(0,1)$ there is $C>0$ with $N_h(n,\delta)\le Cn$ for all $n\ge1$.
--
--   Clause 1 alone is posed on the platform (Open) as `AgnGaussTomo.lemma_2_8`.
--
--   Differences from the source:
--   - reading: "$\hat V$ its estimate as in Theorem 10" in (S108) → (S108) for every $\hat V$ with $0\le\hat V-V\le\frac{2\zeta}{1-\zeta}(V+\mathbb 1)$, $\zeta\in(0,1)$; reason: the proof uses only (S97), which holds on the success event of Theorem 10
--   - reading: "with at least $1-\delta$ probability" for a Williamson decomposition of $\hat V$ → an event of probability at least $1-\delta$ on which the bound holds for every Williamson decomposition of $\hat V$; reason: the decomposition is not unique and the lemma does not fix one
--   - encoding: $N_h(n,\delta)=O(n)$ → $\forall\delta\in(0,1)\ \exists C>0\ \forall n\ge1:\ N_h(n,\delta)\le Cn$; reason: explicit constant, depending on $\delta$ as the O does
--   - encoding: "with probability at least $1-\delta$, P holds" → a measurable event of probability at least $1-\delta$ on which P holds (`WithProbAtLeast`); reason: the inner-measure form; it never uses the outer measure of a non-measurable set
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 12, p. 26, Eqs. (S107)-(S109)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-- **Lemma 12 (adaptive step to reduce the squeezing).** arXiv:2508.14979v2, Lemma 12, p. 26,
Eqs. (S107)-(S109).

1. (S108) Let `V` be a valid covariance matrix and `V̂` an estimate as in Theorem 10, i.e.
   `0 ≤ V̂ − V ≤ (2ζ/(1 − ζ))(V + 𝟙)` (S97) for some `ζ ∈ (0, 1)`, with a Williamson decomposition
   `V̂ = Ŝ D̂ Ŝᵀ`. Then `V_new = Ŝ⁻¹ V Ŝ⁻ᵀ` satisfies
   `‖V_new⁻¹‖∞ ≤ √(1 + (2ζ/(1 − ζ))(‖V⁻¹‖∞ + 1))`.
2. If `ρ = ρ(V, m)` is measured by heterodyne detection `N` times and `ζ ≤ 1/4`
   (`ζ = 2χ/√N + 2χ²/N`, `χ = √(2n) + √(2 log(2/δ))`), then with probability at least `1 − δ`
   the estimate `V̂` of Theorem 10 satisfies `‖V_new⁻¹‖∞ ≤ √(5/3 + (2/3)‖V⁻¹‖∞)` for every
   Williamson decomposition of `V̂`.
3. `N > N_h(n, δ) = 80(√(2n) + √(2 log(2/δ)))²` guarantees `ζ ≤ 1/4`, and `N_h(n, δ) = O(n)`
   (for each `δ` there is `C` with `N_h(n, δ) ≤ C n` for all `n ≥ 1`).

**Formalization Note.** Clause 1 is stated on the deterministic event (S97) on which the paper
applies it. Clause 2 quantifies over all Williamson decompositions inside the event. -/
theorem lemma_12 :
    (∀ (n : ℕ) (V Vhat S : OscillatorCovariance (Fin n)) (d : Fin n → ℝ) (ζ : ℝ),
      IsValidCov V → 0 < ζ → ζ < 1 → (Vhat - V).PosSemidef →
      ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef →
      IsWilliamsonDecomp Vhat S d →
      AgnGaussTomo.opNorm (S⁻¹ * V * S⁻¹.transpose)⁻¹ ≤
        Real.sqrt (1 + 2 * ζ / (1 - ζ) * (AgnGaussTomo.opNorm V⁻¹ + 1))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ), 1 ≤ N → zeta (chi (2 * n) δ) N ≤ 1 / 4 →
      WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
        ∀ (S : OscillatorCovariance (Fin n)) (d : Fin n → ℝ),
          IsWilliamsonDecomp (hetEstimate n δ r).2 S d →
          AgnGaussTomo.opNorm (S⁻¹ * V * S⁻¹.transpose)⁻¹ ≤
            Real.sqrt (5 / 3 + 2 / 3 * AgnGaussTomo.opNorm V⁻¹))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ), NhBound n δ < N →
      zeta (chi (2 * n) δ) N ≤ 1 / 4) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → NhBound n δ ≤ C * n) := by sorry

end GaussEITomo
