-- Prove2me | Theorems.hex_73.hex_81.Thm_WastefulSignaling_equation_11
-- name    : WastefulSignaling.equation_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:06.789779+00:00
-- url     : https://prove2.me/theorems/73813d02-6ab9-56ba-9cf1-9401fbd15e23
-- title:
--   One prize, power types, isoelastic cost: W = (N−1)z/((N−1)z+σ)
-- statement:
--   In the symmetric one-prize tournament with $N\ge2$ agents, $F(\theta)=\theta^z$ ($z>0$) and cost $D(a)\theta^{-\sigma}$ ($\sigma>0$, satisfying Assumption 1 part 2), every separating equilibrium of an agent's induced game has $W(\theta)=\frac{(N-1)z}{(N-1)z+\sigma}$ for every $\theta\in(0,1]$; for $z=\sigma=1$ this is $(N-1)/N$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - reading: the tournament's (symmetric) separating equilibrium → agent i's induced game with benefit s·P_{{1..N}∖{i},1}, all opponents with F = θ^z; reason: the paper's reduction (pp. 15–16); P_{J,1} = θ^{(N−1)z}
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Equation (11), p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic
import Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Equation (11)** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Equation (11), p. 15 (PDF p. 16)). In the symmetric one-prize tournament with `N ≥ 2` agents,
power-function type distribution `F(θ) = θ^z` (`z > 0`) and isoelastic cost
`C(a, θ) = D(a)θ^{−σ}` (`σ > 0`), the waste ratio is the constant
`W(θ) = (N − 1)z/((N − 1)z + σ)`; in particular, for `z = 1` and `σ = 1` it is `(N − 1)/N`.

**Formalization Note.** Agent `i ∈ {1, …, N}` faces the `N − 1` opponents `{1..N}∖{i}`, each with
`F(θ) = θ^z`; her benefit is `s · P_{J,1}(θ)` (`= s · θ^{(N−1)z}`). The cost `D · θ^{−σ}`
satisfies Assumption 1 part 2 on `[0, 1]` and `D ≥ 0`. `A` is any separating equilibrium; the
conclusion holds at every `θ ∈ (0, 1]`. -/
theorem equation_11 (N : ℕ) (hN : 2 ≤ N) (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (z σ s : ℝ) (hz : 0 < z) (hσ : 0 < σ) (hs : 0 < s) (D : ℝ → ℝ)
    (hD : ∀ a, 0 ≤ a → 0 ≤ D a) (hC : CostAssumption 1 (mulCost D (isoStrain σ)))
    (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure 1 (tournamentBenefit s (fun _ t => t ^ z) N 1 i)
      (mulCost D (isoStrain σ)) A) :
    ∀ θ ∈ Ioc (0 : ℝ) 1,
      waste (tournamentBenefit s (fun _ t => t ^ z) N 1 i) (mulCost D (isoStrain σ)) A θ =
          ((N : ℝ) - 1) * z / (((N : ℝ) - 1) * z + σ) ∧
        (z = 1 → σ = 1 →
          waste (tournamentBenefit s (fun _ t => t ^ z) N 1 i) (mulCost D (isoStrain σ)) A θ =
            ((N : ℝ) - 1) / N) := by sorry

end WastefulSignaling
