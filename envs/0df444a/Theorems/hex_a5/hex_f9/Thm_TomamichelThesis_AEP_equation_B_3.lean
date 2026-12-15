-- Prove2me | Theorems.hex_a5.hex_f9.Thm_TomamichelThesis_AEP_equation_B_3
-- name    : TomamichelThesis.AEP.equation_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:35.435296+00:00
-- url     : https://prove2.me/theorems/a5f9a85b-e6be-5f98-a9d6-c5a64ad81989
-- title:
--   Equation (B.3) — additivity $S_\alpha(A^{\otimes n}\|B^{\otimes n})=nS_\alpha(A\|B)$
-- statement:
--   For $A,B\in\mathcal P(\mathcal H)$, $\alpha\ge0$ and every $n$, the relative Rényi entropy of the i.i.d. operator $A^{\otimes n}$ relative to $B^{\otimes n}$ is $S_\alpha(A^{\otimes n}\|B^{\otimes n})=nS_\alpha(A\|B)$, where at $\alpha=1$ ($S_1\equiv S$) $\operatorname{tr}A=1$.
--
--   Differences from the source:
--   - reading: "The entropies are additive" for S_α, α ∈ ℝ₀⁺, with S_1 ≡ S set only "in this case" tr(A) = 1 (p. 94) → every α ≥ 0, every n, with the hypothesis α = 1 → tr A = 1; reason: S_1 is defined by the thesis only for tr A = 1; for tr A ≠ 1 the relative entropy is not additive (S(A^{⊗n}‖B^{⊗n}) = n (tr A)^{n−1} S(A‖B))
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: i.i.d. operators ρ^{⊗n}, σ^{⊗n} on H^{⊗n} → tensorPow ρ n indexed by Fin n → ι, (ρ^{⊗n})_{x,y} = ∏ᵢ ρ_{xᵢ,yᵢ}; reason: the n-fold Kronecker power; same operator
--   - encoding: S_0 as the limit α → 0 → renyi 0 A B = log tr(Π_A B); reason: the value of the continuous extension of (6.9) to α → 0
-- source:
--   arXiv:1203.2142v2, Equation (B.3), p. 161

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Equation (B.3)** (Tomamichel, arXiv:1203.2142v2, p. 161, PDF 167). The relative Rényi
entropies are additive: for an i.i.d. operator `A^{⊗n}` relative to another i.i.d. operator
`B^{⊗n}`, `S_α(A^{⊗n}‖B^{⊗n}) = n S_α(A‖B)`.

Stated for `A, B ∈ P(H)`, every `n` and every `α ≥ 0`, with `tr A = 1` at `α = 1` (where
`S_1 ≡ S` is set only for `tr A = 1`, p. 94). -/
theorem equation_B_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (α : ℝ) (hα : 0 ≤ α) (h1 : α = 1 → A.trace = 1) (n : ℕ) :
    renyi α (tensorPow A n) (tensorPow B n) = ((n : ℝ) : EReal) * renyi α A B := by sorry

end TomamichelThesis.AEP
