-- Prove2me | Theorems.hex_5c.hex_e1.Thm_WastefulSignaling_theorem_1
-- name    : WastefulSignaling.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:40.289408+00:00
-- url     : https://prove2.me/theorems/5ce15d7c-fd2b-5cd7-b20c-094fd860676e
-- title:
--   Waste is invariant to stakes and difficulty; constant β/(β+σ) when isoelastic
-- statement:
--   Under multiplicative costs and Assumption 1, for every $\bar\theta\in(0,\infty]$: (1) if two environments $(s_1,B,D_1,S)$ and $(s_2,B,D_2,S)$ share $B$ and $S$, their separating equilibria have the same waste ratio $W(\theta)=C(A(\theta),\theta)/V(\theta)$ at every $\theta\in(0,\bar\theta\rangle$ (invariance to stakes and difficulty); (2) in an isoelastic environment $B(\theta)=\theta^\beta$, $S(\theta)=\theta^{-\sigma}$ ($\beta,\sigma>0$, any admissible $D$, any $s>0$), $W(\theta)=\dfrac{\beta}{\beta+\sigma}$ for every $\theta\in(0,\bar\theta\rangle$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - reading: W(θ) is invariant to stakes (s) and difficulty (D(·)) → equal waste ratios for any two multiplicative environments that share B and S and each satisfy Assumption 1, at every θ ∈ (0, θ̄⟩; reason: invariance means W does not change when only s and D change (proof, p. 8)
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Theorem 1, p. 7 (PDF p. 8)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic

open scoped ENNReal

namespace WastefulSignaling

/-- **Theorem 1** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Theorem 1, p. 7 (PDF p. 8)). Under multiplicative costs:
1. the waste ratio `W(θ)` is invariant to stakes `s` and difficulty `D(·)`;
2. in an isoelastic environment (`B(θ) = θ^β`, `S(θ) = θ^{−σ}`, `β, σ > 0`, any `D`) the waste
   ratio is constant: `W(θ) = β/(β + σ)` for every `θ > 0`.

**Formalization Note.** Every `θ̄ ∈ (0, ∞]` (bounded and unbounded type spaces). Part 1 compares
two multiplicative environments `(s₁, B, D₁, S)` and `(s₂, B, D₂, S)` that share `B` and `S`,
each satisfying Assumption 1, and any separating equilibria `A₁`, `A₂` of them (pure strategies;
every separating equilibrium is pure by Proposition 2): the waste ratios agree at every type
`θ ∈ (0, θ̄⟩`. Part 2 holds for every separating equilibrium of every isoelastic environment
satisfying Assumption 1, at every `θ ∈ (0, θ̄⟩`. Type `0` has `S(0) = ∞` and `C(0, 0) = 0·∞ = 0`
(`isoStrain`). -/
theorem theorem_1 (θbar : ℝ≥0∞) :
    (∀ (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (s₁ s₂ : ℝ) (D₁ D₂ A₁ A₂ : ℝ → ℝ),
      IsMultiplicativeEnv θbar s₁ B D₁ S → IsMultiplicativeEnv θbar s₂ B D₂ S →
      IsSeparatingEqPure θbar (fun t => s₁ * B t) (mulCost D₁ S) A₁ →
      IsSeparatingEqPure θbar (fun t => s₂ * B t) (mulCost D₂ S) A₂ →
      ∀ θ ∈ posTypes θbar,
        waste (fun t => s₁ * B t) (mulCost D₁ S) A₁ θ =
          waste (fun t => s₂ * B t) (mulCost D₂ S) A₂ θ) ∧
    (∀ (β σ s : ℝ) (D A : ℝ → ℝ), 0 < β → 0 < σ →
      IsMultiplicativeEnv θbar s (fun t => t ^ β) D (isoStrain σ) →
      IsSeparatingEqPure θbar (fun t => s * t ^ β) (mulCost D (isoStrain σ)) A →
      ∀ θ ∈ posTypes θbar,
        waste (fun t => s * t ^ β) (mulCost D (isoStrain σ)) A θ = β / (β + σ)) := by sorry

end WastefulSignaling
