-- Prove2me | Theorems.hex_6e.hex_78.Thm_SharpQMix_eq_8
-- name    : SharpQMix.eq_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:48.698482+00:00
-- url     : https://prove2.me/theorems/6e780a7f-8510-5fd2-8c10-9d1adb7cf520
-- title:
--   Eq. (8) — exact representation $[A,\log B]=-pq\int_0^\infty\frac{dt}{q+pt}[\sigma,P_t]$
-- statement:
--   Let $\rho,\sigma$ be density matrices on a finite-dimensional complex Hilbert space with $\sigma>0$, let $0<p<1$, $q=1-p$, $A=p\rho$, $B=p\rho+q\sigma$ (so $B>0$, $0\le A\le B$, $\operatorname{Tr}A=p$, $\operatorname{Tr}B=1$), and $P_t=\{\rho>t\sigma\}$. Then $t\mapsto(q+pt)^{-1}[\sigma,P_t]$ is integrable on $[0,\infty)$ and
--
--   $$
--   [A,\log B]=-pq\int_0^\infty dt\,\frac{1}{q+pt}\,[\sigma,P_t].
--   $$
--
--   This exact identity is the paper's main structural contribution: it writes the commutator as a weighted integral of commutators between a density matrix and spectral projections.
--
--   Differences from the source:
--   - encoding: matrix-valued integral $\int_0^\infty dt$ → entrywise integrability and entrywise integrals over $(0,\infty)$; reason: a Bochner integral in a finite-dimensional space is computed entrywise, and $\{0\}$ is a null set
--   - encoding: $\log B$, $\log(q\sigma)$ and $P_t=\{\rho>t\sigma\}$ → continuous functional calculus of `Real.log` and of the indicator of $(0,\infty)$; reason: on a finite spectrum both functions are continuous, so `cfc` gives the spectral definitions
--   - encoding: $A$, $B$ with $B>0$, $\rho=A/p$, $\sigma=(B-A)/q$ (7) → $\rho,\sigma$ density matrices with $\sigma>0$, $A=p\rho$, $B=p\rho+q\sigma$; reason: the normalization (7) is a bijection between such pairs; $B>0$ follows from $\sigma>0$
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eq. (8), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix

open Matrix MeasureTheory
open scoped ComplexOrder

namespace SharpQMix

/-- **Eq. (8)** (arXiv:2609.39814v1, p. 2), the exact commutator representation. Let `ρ, σ` be
density matrices on a finite-dimensional space with `σ > 0`, let `0 < p < 1`, `q = 1 − p`,
`A = pρ`, `B = pρ + qσ`, and `P_t = {ρ > tσ}`. Then `t ↦ (q + pt)⁻¹ [σ, P_t]` is integrable on
`(0, ∞)` and `[A, log B] = −pq ∫₀^∞ dt (q + pt)⁻¹ [σ, P_t]`; integrals of matrices are taken
entrywise. -/
theorem eq_8 {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (p : ℝ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hσpos : σ.PosDef) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ i j : n,
      IntegrableOn
          (fun t : ℝ => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * comm σ (layerProj ρ σ t) i j)
          (Set.Ioi 0) ∧
        comm ((p : ℂ) • ρ) (matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ)) i j =
          -((p * (1 - p) : ℝ) : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * comm σ (layerProj ρ σ t) i j := by sorry

end SharpQMix
