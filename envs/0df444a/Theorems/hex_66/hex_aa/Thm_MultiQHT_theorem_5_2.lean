-- Prove2me | Theorems.hex_66.hex_aa.Thm_MultiQHT_theorem_5_2
-- name    : MultiQHT.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:15.556272+00:00
-- url     : https://prove2.me/theorems/66aa4d9d-db28-5779-860d-43266e206826
-- title:
--   Theorem 5.2 — almost-exact asymptotics of $\mathrm{Err}^\star(p\rho^{\otimes n},\bar p\sigma^{\otimes n})$, constants $1/2$ and $2$ (factor 4)
-- statement:
--   Let $\rho,\sigma$ be density operators on a separable Hilbert space whose Nussbaum–Szkoła distributions $(P,Q)$ satisfy Cramér's conditions (91), and let $p\in(0,1)$, $\bar p=1-p$. Let $\alpha^\star\in(0,1)$ satisfy (92) $C(\rho,\sigma)=-\log\operatorname{Tr}[\rho^{\alpha^\star}\sigma^{1-\alpha^\star}]$, and put
--   $$g(n)=\frac{p^{\alpha^\star}\bar p^{1-\alpha^\star}}{\alpha^\star(1-\alpha^\star)\sqrt{2\pi nV_{\alpha^\star}(\rho\|\sigma)}}e^{-nC(\rho,\sigma)}.$$
--   Then $\mathrm{Err}^\star(p\rho^{\otimes n},\bar p\sigma^{\otimes n})\asymp g(n)$ up to the factor 4, with the constants of the proof. That is, for every $\delta>0$ and all sufficiently large $n$:
--   $$(\tfrac12-\delta)\,g(n)\le\mathrm{Err}^\star(p\rho^{\otimes n},\bar p\sigma^{\otimes n})\le(2+\delta)\,g(n).$$
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: n copies ρ^{⊗n} on the Hilbert tensor power H^{⊗n} → n = k + 1 with the published HayashiHoeffding.opTensorPow ρ k = ρ^{⊗(k+1)} on tensorPow H k; reason: the published tensor power is the completed Hilbert tensor product; only large n matters in an asymptotic statement; same instances
--   - encoding: (91a) P ⊥̸ Q and (91b) P ∝̸ Q on the common support → NonOrthogonal P Q (some point with P > 0 and Q > 0) and NonDegenerate P Q (log(P/Q) takes two different values on the common support); reason: literal transcriptions of the two conditions; same instances
--   - reading: (P, Q) are non-lattice (not defined in the paper) → NonLattice P Q: the values log(P/Q) on the common support {P > 0, Q > 0} lie in no lattice a + hℤ with h > 0; reason: the standard Cramér non-lattice condition for the log-likelihood ratio, the only random variable whose law enters the strong large deviation theorem used in the proof
--   - reading: (91d) d/dα log Tr[ρ^α σ^{1−α}] at 0⁺ is < 0 and at 1⁻ is > 0 → Interiority ρ σ: some α ∈ (0,1) has Tr[ρ^α σ^{1−α}] < Tr[ρ⁰ σ], and some α ∈ (0,1) has Tr[ρ^α σ^{1−α}] < Tr[ρ σ⁰]; reason: ψ(α) = log Tr[ρ^α σ^{1−α}] is convex on [0,1] and continuous at the endpoints with ψ(0) = log Tr[ρ⁰σ], ψ(1) = log Tr[ρσ⁰]; for such ψ, ψ′(0⁺) < 0 iff ψ(α) < ψ(0) for some α, and likewise at 1 (derivatives −∞, +∞ included); avoids Lean derivative junk values
--   - reading: ≍ up to the factor 4 (two-sided bounds by constant multiples) → for every δ > 0, eventually (1/2 − δ) g(n) ≤ Err⋆ ≤ (2 + δ) g(n); reason: the constants 1/2 and 2 are those of the proof, (96); Remark 5.3 states the ratio 4 + o(1); this implies the bare ≍
--   - encoding: α⋆ ∈ (0,1), the unique solution of (92) (Fact 5.1) → a binder αs ∈ (0,1) with chernoffDist ρ σ = −log Tr[ρ^{αs} σ^{1−αs}]; reason: under (91), Fact 5.1 gives exactly one such α⋆, so quantifying over it is the same statement
--   - encoding: V_{α⋆}(ρ‖σ) (93) and e^{−nC(ρ,σ)} → tiltedVar of the Nussbaum–Szkoła pair and Real.exp(−n · C.toReal); reason: C(ρ,σ) is finite under (91a); V is the variance of log P/Q under P_{α⋆}, as defined
-- source:
--   arXiv:2606.06246v1, Theorem 5.2, p. 13

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_1a.hex_73.Def_HayashiHoeffding_opTensorPow
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences

open QAlgorithms.Papers.Independent.Next46.P02 Filter

/-!
Theorem 5.2 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 13 (almost-exact asymptotics
for symmetric hypothesis testing), on a separable, possibly infinite-dimensional Hilbert space.

* `(P, Q)` are the Nussbaum–Szkoła distributions of arbitrary complete orthonormal eigenbases
  `(u, a)` of `ρ` and `(v, b)` of `σ`; Cramér's conditions (91) are `CramerSymm ρ σ P Q`.
* `α⋆ ∈ (0, 1)` is given with its defining property (92) `C(ρ, σ) = − log Tr[ρ^{α⋆} σ^{1−α⋆}]`
  (unique by Fact 5.1). `V_{α⋆}(ρ‖σ) = Var_{P_{α⋆}}[log P/Q]` (93).
* `n = k + 1` copies (`HayashiHoeffding.opTensorPow ρ k = ρ^{⊗(k+1)}`).
* "`≍` up to the factor 4" is stated with the constants of the proof (96): for every `δ > 0`,
  eventually `(1/2 − δ) g(n) ≤ Err⋆(pρ^{⊗n}, p̄σ^{⊗n}) ≤ (2 + δ) g(n)`, `g(n)` the right side of (95).
-/

namespace MultiQHT

/-- Theorem 5.2 (95): `Err⋆(pρ^{⊗n}, p̄σ^{⊗n}) ≍ p^{α⋆} p̄^{1−α⋆} / (α⋆(1 − α⋆) √(2πnV_{α⋆}(ρ‖σ)))
· e^{−nC(ρ,σ)}` up to the factor 4, with lower constant `1/2` and upper constant `2`. -/
theorem theorem_5_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hσ : HayashiHoeffding.IsDensityOp σ)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis ρ u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis σ v b)
    (hcr : CramerSymm ρ σ (nsP a u v) (nsQ u b v))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (αs : ℝ) (hαs : αs ∈ Set.Ioo (0 : ℝ) 1) (h92 : chernoffDist ρ σ = negLogE (petzTr ρ σ αs)) :
    let g : ℕ → ℝ := fun n =>
      p ^ αs * (1 - p) ^ (1 - αs) /
          (αs * (1 - αs) * Real.sqrt (2 * Real.pi * n * tiltedVar αs (nsP a u v) (nsQ u b v))) *
        Real.exp (-(n * (chernoffDist ρ σ).toReal))
    (∀ δ > 0, ∀ᶠ k : ℕ in atTop,
        (1 / 2 - δ) * g (k + 1) ≤
          errStar ![(p : ℂ) • HayashiHoeffding.opTensorPow ρ k,
            ((1 - p : ℝ) : ℂ) • HayashiHoeffding.opTensorPow σ k]) ∧
      (∀ δ > 0, ∀ᶠ k : ℕ in atTop,
        errStar ![(p : ℂ) • HayashiHoeffding.opTensorPow ρ k,
            ((1 - p : ℝ) : ℂ) • HayashiHoeffding.opTensorPow σ k] ≤
          (2 + δ) * g (k + 1)) := by sorry

end MultiQHT
