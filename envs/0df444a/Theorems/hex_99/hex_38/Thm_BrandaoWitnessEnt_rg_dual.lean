-- Prove2me | Theorems.hex_99.hex_38.Thm_BrandaoWitnessEnt_rg_dual
-- name    : BrandaoWitnessEnt.rg_dual
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:02.635557+00:00
-- url     : https://prove2.me/theorems/99381791-f0ea-515b-b933-6b0fc2d05457
-- title:
--   Dual representation of R_G (p. 4) — $R_G=E$ with $M=\{W\preceq I\}$, and $R=E$ with $M=\{\operatorname{Tr}(W\sigma)\le1\ \forall\sigma\in S\}$
-- statement:
--   Let $r\ge1$ and $\rho$ a density operator. Then
--   * $R_G(\rho)$, the minimal $s\ge0$ such that $(\rho+s\pi)/(1+s)$ is $r$-separable for some density operator $\pi$ (Eq. (13)), equals $\max\{0,-\inf\{\operatorname{Re}\operatorname{Tr}(W\rho):W$ an $r$-witness, $W\preceq I\}\}$;
--   * $R(\rho)$, the same minimum with $\pi$ $r$-separable, equals $\max\{0,-\inf\{\operatorname{Re}\operatorname{Tr}(W\rho):W$ an $r$-witness, $\operatorname{Re}\operatorname{Tr}(W\sigma)\le1$ for every $r$-separable state $\sigma\}\}$.
--
--   Differences from the source:
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: min over W ∈ M → sInf of {Re Tr(Wρ) | W ∈ M}; reason: the value set is bounded below for these sets, so the infimum is the paper's minimum; Lean's sInf ∅ = 0 gives E = 0, as max{0, −min ∅} does
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Dual representation of R_G (p. 4), p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_f5.hex_2a.Def_BrandaoWitnessEnt_Robustness

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Dual representation of `R_G`** (p. 4). At every separability level `r ≥ 1` and for every
density operator `ρ`: (i) the generalized robustness (Eq. (13)) equals the witnessed
entanglement with `M = {W ∈ W_r | W ⪯ I}`; (ii) the robustness `R` equals the witnessed
entanglement with `M = {W ∈ W_r | Tr(Wσ) ≤ 1 for every r-separable σ}`. -/
theorem rg_dual {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (hr : 1 ≤ r) (ρ : Op d) (hρ : IsDensity ρ) :
    RG r ρ = witnessedEnt r {W : Op d | ((1 : Op d) - W).PosSemidef} ρ ∧
    Rob r ρ = witnessedEnt r {W : Op d | ∀ σ ∈ SepR d r, expect W σ ≤ 1} ρ := by sorry

end BrandaoWitnessEnt
