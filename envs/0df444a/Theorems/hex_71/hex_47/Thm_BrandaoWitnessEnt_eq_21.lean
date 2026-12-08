-- Prove2me | Theorems.hex_71.hex_47.Thm_BrandaoWitnessEnt_eq_21
-- name    : BrandaoWitnessEnt.eq_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:33.651678+00:00
-- url     : https://prove2.me/theorems/7147ce30-c19d-5e5e-a737-2c6099427e44
-- title:
--   Eq. (21) (corrected: label $E_{n:m}$ for the printed $E_{m:n}$) — $E_{n:m}(\rho)=\min\{ms+nt\}$, strong duality
-- statement:
--   Let $r\ge1$, $n,m\ge0$ and $\rho$ a density operator. Then $E_{n:m}(\rho)$ (witnesses with $-nI\preceq W\preceq mI$) is the minimum, attained, of $ms+nt$ over $s,t\ge0$, density operators $\pi_1,\pi_2$ and an $r$-separable state $\sigma$ with
--   $$\rho+s\pi_1=(1+s-t)\sigma+t\pi_2 .$$
--
--   Differences from the source:
--   - correction: the printed label E_{m:n} → E_{n:m} (first index n = lower bound −nI, second m = upper bound mI, as defined on p. 4); reason: notation: the objective ms + nt pairs m with W ⪯ mI and n with W ⪰ −nI, which is E_{n:m} of Sec. III.A; the proof of Proposition 8 uses it as E_{n:1} = s + nt. No case is excluded
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: minimize ms + nt → IsLeast of the set of values; reason: states that the minimum is attained and equals E_{n:m}(ρ)
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (21), p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (21)** (p. 4). At every separability level `r ≥ 1`, for every `n, m ≥ 0` and every
density operator `ρ`, `E_{n:m}(ρ)` is the minimum of `m s + n t` over `s, t ≥ 0`, density
operators `π₁, π₂` and `r`-separable `σ` with `ρ + s π₁ = (1 + s − t) σ + t π₂` (strong duality,
attained). -/
theorem eq_21 {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (hr : 1 ≤ r) (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (ρ : Op d) (hρ : IsDensity ρ) :
    IsLeast {x : ℝ | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ∃ π₁ π₂ σ : Op d, IsDensity π₁ ∧
      IsDensity π₂ ∧ σ ∈ SepR d r ∧ ρ + s • π₁ = (1 + s - t) • σ + t • π₂ ∧
      x = m * s + n * t} (Enm r n m ρ) := by sorry

end BrandaoWitnessEnt
