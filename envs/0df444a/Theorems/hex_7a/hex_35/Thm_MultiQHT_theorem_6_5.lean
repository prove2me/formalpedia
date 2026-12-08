-- Prove2me | Theorems.hex_7a.hex_35.Thm_MultiQHT_theorem_6_5
-- name    : MultiQHT.theorem_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:57.941359+00:00
-- url     : https://prove2.me/theorems/7a358006-fffe-5f25-8b7b-14f7611e0081
-- title:
--   Theorem 6.5 — almost-exact asymptotics of the type-I error at type-II level $e^{-nR}$, within $2^{\pm1/\alpha^\star}$ (factor $2^{2/\alpha^\star}$)
-- statement:
--   Let $\rho,\sigma$ be density operators on a separable Hilbert space with Nussbaum–Szkoła distributions $(P,Q)$ satisfying (126): $D_0(\rho\|\sigma)<D(\rho\|\sigma)$, and $(P,Q)$ non-lattice. Let $R$ be a rate with $D_0(\rho\|\sigma)<R<D(\rho\|\sigma)$, and let $\alpha^\star\in(0,1)$ be the parameter of (127):
--   $$E(R)=\tfrac{1-\alpha^\star}{\alpha^\star}\big(D_{\alpha^\star}(\rho\|\sigma)-R\big).$$
--   Write $E_\rho(n)=\mathrm{Err}^{(I)}_{e^{-nR}}(\rho^{\otimes n}\|\sigma^{\otimes n})$ and $E_P(n)=\mathrm{Err}^{(I)}_{e^{-nR}}(P^{\otimes n}\|Q^{\otimes n})$. Then:
--
--   (131) $2^{-1/\alpha^\star}(1-o(1))E_P(n)\le E_\rho(n)\le2^{1/\alpha^\star}(1+o(1))E_P(n)$.
--
--   (132) $E_\rho(n)\asymp h(n)$ up to the factor $2^{2/\alpha^\star}$, where
--   $$h(n)=\frac1{1-\alpha^\star}\Big(\frac1{\alpha^\star}\Big)^{\frac{1-\alpha^\star}{\alpha^\star}}(2\pi nV_{\alpha^\star}(\rho\|\sigma))^{-\frac1{2\alpha^\star}}e^{-nE(R)}.$$
--   With the constants of the proof: for every $\delta>0$ and all large $n$, $(2^{-1/\alpha^\star}-\delta)h(n)\le E_\rho(n)\le(2^{1/\alpha^\star}+\delta)h(n)$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: n copies ρ^{⊗n} on the Hilbert tensor power H^{⊗n} → n = k + 1 with the published HayashiHoeffding.opTensorPow ρ k = ρ^{⊗(k+1)} on tensorPow H k; reason: the published tensor power is the completed Hilbert tensor product; only large n matters in an asymptotic statement; same instances
--   - reading: (P, Q) are non-lattice (not defined in the paper) → NonLattice P Q: the values log(P/Q) on the common support {P > 0, Q > 0} lie in no lattice a + hℤ with h > 0; reason: the standard Cramér non-lattice condition for the log-likelihood ratio, the only random variable whose law enters the strong large deviation theorem used in the proof
--   - encoding: D(ρ‖σ) (23) and D_0(ρ‖σ) → D(ρ‖σ) = D(P‖Q) ∈ [0, ∞] (Fact 2.2 (v), KL of the Nussbaum–Szkoła distributions) and D_0 = −log Tr[ρ⁰σ] in EReal; reason: Fact 2.2 (v) identifies the two; in infinite dimension Tr[ρ(log ρ − log σ)] is defined by this expansion; D_0 is the continuous extension of (22) at 0
--   - encoding: (126a) D_0(ρ‖σ) < D(ρ‖σ) as a hypothesis → not a separate binder; reason: it follows from the rate condition D_0 < R < D, which the theorem assumes; no instance changes
--   - encoding: α⋆ ∈ (0,1), the unique parameter for (127) (Fact 6.4) → a binder αs ∈ (0,1) with errExponent ρ σ R = ((1−αs)/αs)(D_{αs}(ρ‖σ) − R); reason: Fact 6.4 gives existence and uniqueness under (126), so quantifying over it is the same statement
--   - encoding: Err^{(I)}_{e^{−nR}}(P^{⊗n}‖Q^{⊗n}) → classicalErrI on the product distributions nsPow P n, nsPow Q n over (ι × κ)^n; reason: (106) for the diagonal operators P^{⊗n}, Q^{⊗n}: the traces depend only on the diagonal of the test, which ranges over all functions into [0, 1]; same value
--   - reading: (131) 1 ∓ o(1) → ∃ δ : ℕ → ℝ with δ → 0 such that the bound with 1 ∓ δ_n holds for all large n; reason: the meaning of o(1)
--   - reading: (132) ≍ up to the factor 2^{2/α⋆} → for every δ > 0, eventually (2^{−1/α⋆} − δ) h(n) ≤ E_ρ(n) ≤ (2^{1/α⋆} + δ) h(n); reason: constants of the proof: (133) gives 2^{±1} and the Taylor step on p. 17 gives 2^{±(1−α⋆)/α⋆}; their ratio is the stated factor, and the bounds imply ≍
--   - encoding: V_{α⋆}(ρ‖σ) (129) and e^{−nE(R)} → tiltedVar of the Nussbaum–Szkoła pair and Real.exp(−n · E(R).toReal); reason: E(R) is finite here, because D_{α⋆} is finite when D_0 < R is finite
-- source:
--   arXiv:2606.06246v1, Theorem 6.5, p. 17

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_1a.hex_73.Def_HayashiHoeffding_opTensorPow
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences
import Definitions.hex_c9.hex_71.Def_MultiQHT_Testing

open QAlgorithms.Papers.Independent.Next46.P02 Filter
open scoped Topology ENNReal

/-!
Theorem 6.5 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 17 (almost-exact asymptotics
for asymmetric hypothesis testing), for density operators on a separable, possibly
infinite-dimensional Hilbert space.

* `(P, Q)` are the Nussbaum–Szkoła distributions of arbitrary complete orthonormal eigenbases
  `(u, a)` of `ρ`, `(v, b)` of `σ`. `D_0(ρ‖σ) = petzDiv ρ σ 0` and `D(ρ‖σ) = D(P‖Q)` (Fact 2.2 (v))
  in `[0, +∞]`. (126a) `D_0(ρ‖σ) < D(ρ‖σ)` is implied by the rate condition `D_0 < R < D` and is
  therefore not repeated as a hypothesis; (126b) is `NonLattice P Q`.
* `α⋆ ∈ (0, 1)` is given with its defining property (127) `E(R) = ((1 − α⋆)/α⋆)(D_{α⋆}(ρ‖σ) − R)`
  (unique by Fact 6.4); `V_{α⋆}(ρ‖σ) = Var_{P_{α⋆}}[log P/Q]` (129).
* `n = k + 1` copies; `Err^{(I)}(P^{⊗n}‖Q^{⊗n})` is (106) for the diagonal operators of the product
  distributions on `(ι × κ)^n` (`classicalErrI`, randomized tests).
* (131)'s `1 ∓ o(1)` is `1 ∓ δ_n` with `δ_n → 0`; "(132) `≍` up to the factor `2^{2/α⋆}`" is stated
  with the constants of the proof ((133) and the Taylor step on p. 17): for every `δ > 0`, eventually
  `(2^{−1/α⋆} − δ) h(n) ≤ Err^{(I)}_{e^{−nR}}(ρ^{⊗n}‖σ^{⊗n}) ≤ (2^{1/α⋆} + δ) h(n)`.
-/

namespace MultiQHT

/-- Theorem 6.5: for every rate `D_0(ρ‖σ) < R < D(ρ‖σ)`, (131)
`2^{−1/α⋆}(1 − o(1)) Err^{(I)}_{e^{−nR}}(P^{⊗n}‖Q^{⊗n}) ≤ Err^{(I)}_{e^{−nR}}(ρ^{⊗n}‖σ^{⊗n})
≤ 2^{1/α⋆}(1 + o(1)) Err^{(I)}_{e^{−nR}}(P^{⊗n}‖Q^{⊗n})`, and (132)
`Err^{(I)}_{e^{−nR}}(ρ^{⊗n}‖σ^{⊗n}) ≍ (1 − α⋆)⁻¹ (1/α⋆)^{(1−α⋆)/α⋆} (2πnV_{α⋆}(ρ‖σ))^{−1/(2α⋆)} e^{−nE(R)}`
up to the factor `2^{2/α⋆}`. -/
theorem theorem_6_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hσ : HayashiHoeffding.IsDensityOp σ)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis ρ u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis σ v b)
    (h126b : NonLattice (nsP a u v) (nsQ u b v))
    (R : ℝ) (hR0 : petzDiv ρ σ 0 < (R : EReal))
    (hR1 : (R : EReal) < ((relEntNS (nsP a u v) (nsQ u b v) : ℝ≥0∞) : EReal))
    (αs : ℝ) (hαs : αs ∈ Set.Ioo (0 : ℝ) 1)
    (h127 : errExponent ρ σ R = (((1 - αs) / αs : ℝ) : EReal) * (petzDiv ρ σ αs - (R : EReal))) :
    let Eρ : ℕ → ℝ := fun k =>
      errI (Real.exp (-((k + 1 : ℕ) * R))) (HayashiHoeffding.opTensorPow ρ k)
        (HayashiHoeffding.opTensorPow σ k)
    let EP : ℕ → ℝ := fun k =>
      classicalErrI (Real.exp (-((k + 1 : ℕ) * R))) (nsPow (nsP a u v) (k + 1))
        (nsPow (nsQ u b v) (k + 1))
    let h : ℕ → ℝ := fun n =>
      1 / (1 - αs) * (1 / αs) ^ ((1 - αs) / αs) *
        (2 * Real.pi * n * tiltedVar αs (nsP a u v) (nsQ u b v)) ^ (-(1 / (2 * αs))) *
        Real.exp (-(n * (errExponent ρ σ R).toReal))
    -- (131), lower bound
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, (2 : ℝ) ^ (-(1 / αs)) * (1 - δ k) * EP k ≤ Eρ k) ∧
    -- (131), upper bound
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, Eρ k ≤ (2 : ℝ) ^ (1 / αs) * (1 + δ k) * EP k) ∧
    -- (132), lower constant `2^{−1/α⋆}`
    (∀ δ > 0, ∀ᶠ k : ℕ in atTop, ((2 : ℝ) ^ (-(1 / αs)) - δ) * h (k + 1) ≤ Eρ k) ∧
    -- (132), upper constant `2^{1/α⋆}`
    (∀ δ > 0, ∀ᶠ k : ℕ in atTop, Eρ k ≤ ((2 : ℝ) ^ (1 / αs) + δ) * h (k + 1)) := by sorry

end MultiQHT
