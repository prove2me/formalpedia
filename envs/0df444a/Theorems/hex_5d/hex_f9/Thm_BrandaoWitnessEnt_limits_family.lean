-- Prove2me | Theorems.hex_5d.hex_f9.Thm_BrandaoWitnessEnt_limits_family
-- name    : BrandaoWitnessEnt.limits_family
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:55.170315+00:00
-- url     : https://prove2.me/theorems/5df9ea11-faa7-56aa-a22b-21f131271f4f
-- title:
--   Limits of E_{n:m} (p. 4) — $E_{n:m}\to n\,BSA$ as $m\to\infty$ and $E_{n:m}\to m\,R_G$ as $n\to\infty$
-- statement:
--   Let $r\ge1$ be a separability level and $\rho$ a density operator of a $k$-partite split. Let $BSA$ (Eq. (16)) and $R_G$ (Eq. (13)) be the primal quantities, both with respect to the $r$-separable states. Then
--   * for every $n\ge0$: $\lim_{m\to\infty}E_{n:m}(\rho)=n\,BSA(\rho)$;
--   * for every $m\ge0$: $\lim_{n\to\infty}E_{n:m}(\rho)=m\,R_G(\rho)$.
--
--   The limits are taken over the real parameter.
--
--   Differences from the source:
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: lim_{m→∞}, lim_{n→∞} (n, m real, p. 4) → Tendsto along atTop in ℝ; reason: the paper's parameters are real; the limit over ℕ follows
--   - encoding: a level of Eq. (3) (m ≥ 1) → hypothesis 1 ≤ r; reason: level 0 is not a separability level; there Sep is empty
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Limits of E_{n:m} (p. 4), p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_f5.hex_2a.Def_BrandaoWitnessEnt_Robustness

open Filter Topology
open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Limits of `E_{n:m}`** (p. 4). At every separability level `r ≥ 1` and for every density
operator `ρ` of a `k`-partite split: `E_{n:m}(ρ) → n·BSA(ρ)` as `m → ∞` (each `n ≥ 0`), and
`E_{n:m}(ρ) → m·R_G(ρ)` as `n → ∞` (each `m ≥ 0`), with `BSA` and `R_G` the primal quantities
of Eqs. (16) and (13). The parameters are real and the limits are along `atTop` in `ℝ`. -/
theorem limits_family {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (hr : 1 ≤ r) (ρ : Op d)
    (hρ : IsDensity ρ) :
    (∀ n : ℝ, 0 ≤ n → Tendsto (fun m : ℝ => Enm r n m ρ) atTop (𝓝 (n * BSA r ρ))) ∧
    (∀ m : ℝ, 0 ≤ m → Tendsto (fun n : ℝ => Enm r n m ρ) atTop (𝓝 (m * RG r ρ))) := by sorry

end BrandaoWitnessEnt
