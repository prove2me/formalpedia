-- Prove2me | Theorems.hex_b6.hex_1b.Thm_MultiQHT_proposition_6_7
-- name    : MultiQHT.proposition_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:42.854853+00:00
-- url     : https://prove2.me/theorems/b61baceb-2133-5fec-b458-8b4045e37a40
-- title:
--   Proposition 6.7 — improved third-order converse $D^\varepsilon_H(\rho^{\otimes n}\|\sigma^{\otimes n})\le nD+\sqrt{nV}\Phi^{-1}(\varepsilon)+\frac12\log n+O(1)$
-- statement:
--   Let $\rho,\sigma$ be density operators on a separable Hilbert space with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $\rho\ne\sigma$, whose Nussbaum–Szkoła distributions satisfy $\operatorname{Tr}[P|\log P-\log Q|^3]<\infty$. Then for every $\varepsilon\in(0,1)$:
--   $$D^\varepsilon_H(\rho^{\otimes n}\|\sigma^{\otimes n})\le nD(\rho\|\sigma)+\sqrt{nV(\rho\|\sigma)}\,\Phi^{-1}(\varepsilon)+\tfrac12\log n+O(1).$$
--   Here $\Phi^{-1}(\varepsilon)=\sup\{u:\int_{-\infty}^u(2\pi)^{-1/2}e^{-t^2/2}dt\le\varepsilon\}$ and $V(\rho\|\sigma)=\operatorname{Tr}[\rho(\log\rho-\log\sigma)^2]-D(\rho\|\sigma)^2$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: n copies ρ^{⊗n} on the Hilbert tensor power H^{⊗n} → n = k + 1 with the published HayashiHoeffding.opTensorPow ρ k = ρ^{⊗(k+1)} on tensorPow H k; reason: the published tensor power is the completed Hilbert tensor product; only large n matters in an asymptotic statement; same instances
--   - encoding: supp(ρ) ⊆ supp(σ) → the closure of the range of ρ is contained in the closure of the range of σ; reason: the support of a positive operator is the closure of its range
--   - encoding: Tr[P |log P − log Q|³] < ∞ → summability of the nonnegative series Σ_x P(x)|log P(x) − log Q(x)|³; reason: a series of nonnegative terms is finite iff it is summable; terms with P = 0 vanish, and Q > 0 wherever P > 0 by the support inclusion
--   - encoding: D(ρ‖σ) and V(ρ‖σ) = Tr[ρ(log ρ − log σ)²] − D² → the Nussbaum–Szkoła expansions: D = (relEntNS P Q).toReal and Σ_x P(x)(log P(x) − log Q(x))² − D²; reason: in infinite dimension log σ is unbounded and these traces are defined by their spectral expansions, which are the Nussbaum–Szkoła moments (Fact 2.2 (v)); D is finite under the third-moment hypothesis
--   - encoding: D^ε_H = −log Err^{(II)}_ε (138) → hypTestDiv in EReal (+∞ if the type-II error is 0); reason: a value +∞ would violate the bound, so nothing is weakened
--   - reading: + O(1) → ∃ K (depending on ρ, σ, ε, not on n) such that the bound with + K holds for all large n; reason: the meaning of an O(1) remainder in an upper bound
-- source:
--   arXiv:2606.06246v1, Proposition 6.7, p. 17

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_1a.hex_73.Def_HayashiHoeffding_opTensorPow
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences
import Definitions.hex_c9.hex_71.Def_MultiQHT_Testing

open QAlgorithms.Papers.Independent.Next46.P02 Filter

/-!
Proposition 6.7 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 17 (improved third-order
converse), for density operators on a separable, possibly infinite-dimensional Hilbert space.

* `supp ρ ⊆ supp σ` is the inclusion of the closures of the ranges.
* `(P, Q)` are the Nussbaum–Szkoła distributions of arbitrary complete orthonormal eigenbases
  `(u, a)` of `ρ` and `(v, b)` of `σ`; `Tr[P |log P − log Q|³] < ∞` is the summability of the
  nonnegative series `Σ_x P(x) |log P(x) − log Q(x)|³`.
* `D(ρ‖σ)` and `V(ρ‖σ) = Tr[ρ(log ρ − log σ)²] − D(ρ‖σ)²` are computed through the
  Nussbaum–Szkoła expansions (`relEntNS`, finite here, and `relEntVar`).
* `D^ε_H = − log Err^{(II)}_ε` (138) in `EReal`; `n = k + 1` copies; `O(1)` is a constant `K`
  (depending on `ρ, σ, ε`, not on `n`) bounding the remainder for all large `n`.
-/

namespace MultiQHT

/-- Proposition 6.7 (139): for every `ε ∈ (0, 1)`,
`D^ε_H(ρ^{⊗n}‖σ^{⊗n}) ≤ nD(ρ‖σ) + √(nV(ρ‖σ)) Φ⁻¹(ε) + (1/2) log n + O(1)`. -/
theorem proposition_6_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hσ : HayashiHoeffding.IsDensityOp σ)
    (hsupp : (LinearMap.range ρ.toLinearMap).topologicalClosure ≤
      (LinearMap.range σ.toLinearMap).topologicalClosure)
    (hne : ρ ≠ σ)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis ρ u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis σ v b)
    (h3 : Summable (fun x : ι × κ =>
      nsP a u v x * |Real.log (nsP a u v x) - Real.log (nsQ u b v x)| ^ 3)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, ∀ᶠ k : ℕ in atTop,
      hypTestDiv ε (HayashiHoeffding.opTensorPow ρ k) (HayashiHoeffding.opTensorPow σ k) ≤
        ((((k + 1 : ℕ) : ℝ) * (relEntNS (nsP a u v) (nsQ u b v)).toReal
          + Real.sqrt (((k + 1 : ℕ) : ℝ) * relEntVar (nsP a u v) (nsQ u b v)) * stdNormalQuantile ε
          + 1 / 2 * Real.log ((k + 1 : ℕ) : ℝ) + K : ℝ) : EReal) := by sorry

end MultiQHT
