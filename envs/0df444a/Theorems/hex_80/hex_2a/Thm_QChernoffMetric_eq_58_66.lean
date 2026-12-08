-- Prove2me | Theorems.hex_80.hex_2a.Thm_QChernoffMetric_eq_58_66
-- name    : QChernoffMetric.eq_58_66
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:22.47792+00:00
-- url     : https://prove2.me/theorems/802a948a-19aa-5749-b5fd-e7aeb0867d77
-- title:
--   Eqs. (58) and (66) — eigenvalue prior of the quantum Chernoff metric and its normalization $C_d$
-- statement:
--   For every $d\ge1$ let $C_d=\int\prod_i\lambda_i^{-1/2}\,\delta(1-\sum_j\lambda_j)\prod_{i<j}(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2\prod_i d\lambda_i$ (Eq. (59) at $r=1$). Then
--   (i) (Eq. (63)) $C_d=\frac{2^d}{\Gamma(d^2/2)}\int_{[0,\infty)^d}\prod_i e^{-t_i^2}\prod_{i<j}(t_i-t_j)^2\,dt$;
--   (ii) (Eq. (66)) for every family $P_0,\dots,P_{d-1}$ of real polynomials, $\deg P_k=k$ with leading coefficient $a_k$, orthonormal for the weight $e^{-t^2}$ on $[0,\infty)$ (Eq. (64)), $C_d=\frac{2^d d!}{\Gamma(d^2/2)}\prod_{k=0}^{d-1}a_k^{-2}$; such a family exists;
--   (iii) (Eq. (58)) the Riemannian volume measure $dV=\sqrt{\det g}\,d\theta$ of the quantum Chernoff metric on the full-rank $d\times d$ density matrices is finite and nonzero, invariant under every unitary conjugation (so the eigenvectors are Haar distributed on $U(d)/U(1)^d$ given the spectrum), and the normalized law of the eigenvalues is
--   $$P(\{\lambda_i\})=\frac1{C_d}\prod_i\frac1{\sqrt{\lambda_i}}\,\delta\Big(1-\sum_j\lambda_j\Big)\prod_{i<j}(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2 .$$
--
--   Differences from the source:
--   - encoding: the measure Πᵢ dλᵢ δ(1 − Σⱼ λⱼ) on the eigenvalue simplex (Eqs. (58)-(59)) → Lebesgue measure on the chart (λ₁, …, λ_{d−1}), λ_d = 1 − Σ λᵢ; reason: the delta-function measure is exactly this chart measure (Jacobian 1)
--   - encoding: orthonormal polynomials P_k = a_k t^k + …, a_k ≠ 0 (Eq. (64)) → every P : ℕ → ℝ[X] with degree P_k = k (k < d) and the orthonormality integrals over (0, ∞), plus existence of such a family; reason: quantifying over every such family states (66) for whichever family the paper takes; the a_k² are the same for all of them
--   - encoding: P[ρ(θ)] is the product of the Haar measure dV_H of U(d)/U(1)^d and P({λᵢ}) (Eqs. (52)-(58)) → invariance of the volume measure under every unitary conjugation and the eigenvalue law for every bounded measurable symmetric test function; reason: a unitarily invariant measure is determined by its spectral law and its conditional law on each unitary orbit is the Haar image; equivalent
--   - encoding: dV = √det g Π dθ_α with g the metric tensor of ds²_QC in independent parameters θ → linear coordinates of the trace-one Hermitian matrices (diagonal entries 1, …, d−1 and real and imaginary parts of the entries above the diagonal); g is the Gram matrix (polarization) of the line element of Eq. (40), defined by its limit; reason: any two parametrizations by independent real parameters change dV by a Jacobian, linear ones by a constant that the normalization removes; the line element is the paper's definition (40), not its closed form
--   - reading: "for a given dimension d" → d ≥ 1; reason: C_d and the density matrices need d ≥ 1
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eqs. (58) and (66), p. 10

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_1f.hex_4d.Def_QChernoffMetric_Prior

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (58) and (66)** — the eigenvalue prior of the quantum Chernoff metric and its
normalization (arXiv:0708.2343v2, p. 10). For every `d ≥ 1`, with `C_d` the simplex integral (59)
(`r = 1`, the measure `δ(1 − Σλⱼ) Πdλᵢ` being Lebesgue measure on the chart `(λ₁, …, λ_{d−1})`):

(i) Eq. (63): `C_d = (2^d/Γ(d²/2)) ∫_{[0,∞)^d} Πᵢ e^{−tᵢ²} Π_{i<j} (tᵢ − tⱼ)² dt`;

(ii) Eq. (66): for every family `P₀, …, P_{d−1}` of real polynomials with `deg P_k = k` that is
orthonormal for the weight `e^{−t²}` on `[0, ∞)` (Eq. (64)),
`C_d = (2^d d!/Γ(d²/2)) Π_{k=0}^{d−1} a_k^{−2}`, `a_k` the leading coefficient of `P_k`; and such a
family exists;

(iii) Eq. (58): the Riemannian volume measure `μ` of the quantum Chernoff metric `ds²_QC` (the
line element of Eq. (40), in linear coordinates of the trace-one Hermitian matrices) on the
full-rank `d × d` density matrices is finite and nonzero; it is invariant under every unitary
conjugation `ρ ↦ VρV†` (so, given the spectrum, the eigenvectors are distributed by the Haar
measure of `U(d)/U(1)^d`); and the normalized law of the eigenvalues has density
`P({λᵢ}) = C_d⁻¹ Πᵢ λᵢ^{−1/2} Π_{i<j} (√λᵢ − √λⱼ)²` on the simplex: for every bounded measurable
symmetric `f`, `μ(univ)⁻¹ ∫ f(spec ρ) dμ(ρ) = ∫_{simplex} f(λ) P(λ) dλ`. -/
theorem eq_58_66 (d : ℕ) (hd : 1 ≤ d) :
    Cd d = 2 ^ d / Real.Gamma ((d : ℝ) ^ 2 / 2) *
        ∫ t in Set.univ.pi (fun _ : Fin d => Set.Ici (0 : ℝ)),
          (∏ i, Real.exp (-(t i) ^ 2)) * ∏ p ∈ ltPairs d, (t p.1 - t p.2) ^ 2 ∧
    (∀ P : ℕ → Polynomial ℝ, (∀ k < d, (P k).degree = k) →
      (∀ k < d, ∀ l < d, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (P k).eval t * (P l).eval t =
        if k = l then 1 else 0) →
      Cd d = 2 ^ d * (d.factorial : ℝ) / Real.Gamma ((d : ℝ) ^ 2 / 2) *
        ∏ k ∈ Finset.range d, ((P k).leadingCoeff ^ 2)⁻¹) ∧
    (∃ P : ℕ → Polynomial ℝ, (∀ k < d, (P k).degree = k) ∧
      ∀ k < d, ∀ l < d, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (P k).eval t * (P l).eval t =
        if k = l then 1 else 0) ∧
    (0 < qcVolume d Set.univ ∧ qcVolume d Set.univ < ⊤ ∧
      (∀ V : Mat d, V ∈ unitaryGroup (Fin d) ℂ →
        (qcVolume d).map (fun θ => coordsOf (V * rhoOfCoords θ * Vᴴ)) = qcVolume d) ∧
      ∀ f : (Fin d → ℝ) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        (∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ), f (x ∘ σ) = f x) →
        (∫ θ, f (specVec (rhoOfCoords θ)) ∂(qcVolume d)) / (qcVolume d Set.univ).toReal =
          ∫ x in simplexChart d, f (lamOfChart x) * priorP (lamOfChart x)) := by sorry

end QChernoffMetric
