-- Prove2me | Theorems.hex_b8.hex_4e.Thm_BrandaoWitnessEnt_eq_10
-- name    : BrandaoWitnessEnt.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:04.030094+00:00
-- url     : https://prove2.me/theorems/b84e4d95-610f-5297-9afc-19c82a533eac
-- title:
--   Eq. (10) — $N(\rho)=\max\{0,-\min_{0\preceq W\preceq I}\operatorname{Tr}(W^{T_A}\rho)\}$
-- statement:
--   For every Hermitian $\rho$ on $\mathbb C^a\otimes\mathbb C^b$, the negativity (the sum of the absolute values of the negative eigenvalues of $\rho^{T_A}$) is
--   $$N(\rho)=\max\Big\{0,\ -\min_{0\preceq W\preceq I}\operatorname{Re}\operatorname{Tr}(W^{T_A}\rho)\Big\}.$$
--
--   Differences from the source:
--   - generalization: ρ a state → ρ any Hermitian operator; reason: states are Hermitian; the identity uses only the spectrum of ρ^{T_A}
--   - encoding: min → sInf; reason: the set {0 ⪯ W ⪯ I} is compact, so the infimum is attained
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (10), p. 3

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (10)** (p. 3). For every Hermitian `ρ` on `ℂ^a ⊗ ℂ^b`, the negativity is
`N(ρ) = max {0, −min_{0 ⪯ W ⪯ I} Tr(W^{T_A} ρ)}`. -/
theorem eq_10 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.IsHermitian) :
    bipNegativity ρ = max 0 (-(sInf ((fun W => expect (LyuNegativity.ptA W) ρ) ''
      {W : Matrix (a × b) (a × b) ℂ | W.PosSemidef ∧ (1 - W).PosSemidef}))) := by sorry

end BrandaoWitnessEnt
