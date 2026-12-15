-- Prove2me | Theorems.hex_62.hex_61.Thm_HarrowThesis_UnitaryGates_fact_2_12
-- name    : HarrowThesis.UnitaryGates.fact_2_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:28.835587+00:00
-- url     : https://prove2.me/theorems/6261e260-70e2-532b-b464-1893cbecfa45
-- title:
--   Fact 2.12 — entropy bound $H(\rho)\le(1-p)\log d+1+\log k$ from a $k$-dimensional projector of weight $p$
-- statement:
--   Let $\rho$ be a state of dimension $d$ and $\Pi$ a projector of rank $k\ge1$ with $\operatorname{Tr}\Pi\rho=p$. Then the post-measurement state $\Pi\rho\Pi+(I-\Pi)\rho(I-\Pi)$ of the measurement $\{\Pi,I-\Pi\}$ has entropy at most $-k\frac pk\log\frac pk-(d-k)\frac{1-p}{d-k}\log\frac{1-p}{d-k}$; this equals $H_2(p)+p\log k+(1-p)\log(d-k)$, which is $<1+\log k+(1-p)\log d$ (2.37); moreover $H(\rho)\le H(\Pi\rho\Pi+(I-\Pi)\rho(I-\Pi))$, so $H(\rho)\le(1-p)\log d+1+\log k$. Logarithms base 2, $0\log0=0$, and at $k=d$ the terms with $d-k$ vanish.
--
--   Differences from the source:
--   - encoding: a d-dimensional state ρ and a k-dimensional projector Π → finite type X with d = card X; Π Hermitian with Π² = Π and Tr Π = k; reason: a projector's dimension is its rank, which equals its trace; same instances
--   - reading: "k-dimensional projector" with log k in the bound → 1 ≤ k; reason: at k = 0 the bound contains log 0 = −∞ and is false; the book applies it with k ≥ 1 (Π = |0⟩⟨0|, |R| ≥ 1)
--   - reading: "measuring {Π, I − Π} yields a state" → the post-measurement state ΠρΠ + (I − Π)ρ(I − Π); reason: the state with the outcome discarded; recording the outcome in a classical register gives orthogonal blocks with the same entropy
--   - encoding: 0 log 0 = 0 and, at k = d, the vanishing term (d − k)·((1 − p)/(d − k)) log((1 − p)/(d − k)) → Lean conventions x/0 = 0 and log 0 = 0; reason: these give 0 for those terms, the book's value (at k = d, Π = I and p = 1); elsewhere no division by zero occurs
--   - reading: H_2(p) := −p log p − (1 − p) log p (p. 24) → binEntropy p = −p log p − (1 − p) log(1 − p); reason: typo on p. 24 for the binary entropy; (2.37)'s equality holds only with log(1 − p)
--   - reading: "If we treat k as a constant, then this is (1 − p) log d + O(1)" → not stated separately; reason: a rewording of the preceding explicit bound, with O(1) = 1 + log k
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Fact 2.12, p. 72

import Mathlib
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Fact 2.12**, Harrow, arXiv:quant-ph/0512255v1, p. 72. Let `ρ` be a `d`-dimensional state
and `Π` a `k`-dimensional projector (`k ≥ 1`) with `Tr Πρ = p`. Then measuring `{Π, I − Π}`
yields the state `ΠρΠ + (I − Π)ρ(I − Π)`, whose entropy is no greater than
`−k (p/k) log(p/k) − (d−k) ((1−p)/(d−k)) log((1−p)/(d−k))`
`= H₂(p) + p log k + (1−p) log(d−k) < 1 + log k + (1−p) log d` (2.37);
moreover `H(ρ) ≤ H(ΠρΠ + (I − Π)ρ(I − Π))`, so `H(ρ) ≤ (1 − p) log d + 1 + log k`.
(Logarithms base 2, `0 log 0 = 0`.) -/
theorem fact_2_12 {X : Type} [Fintype X] [DecidableEq X] (ρ P : Matrix X X ℂ) (k : ℕ) (p : ℝ)
    (hρ : HarrowThesis.Resources.IsDensity ρ) (hPh : P.IsHermitian) (hPP : P * P = P) (hk : P.trace = (k : ℂ))
    (hk1 : 1 ≤ k) (hp : (P * ρ).trace = (p : ℂ)) :
    vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ≤
      -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) ∧
    -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) =
      binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) ∧
    binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) <
      1 + Real.logb 2 k + (1 - p) * Real.logb 2 (Fintype.card X) ∧
    vnEntropy ρ ≤ vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ∧
    vnEntropy ρ ≤ (1 - p) * Real.logb 2 (Fintype.card X) + 1 + Real.logb 2 k := by sorry

end HarrowThesis.UnitaryGates
